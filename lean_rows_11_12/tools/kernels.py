"""Check a proof with nanoda, a type checker that is independent of Lean's own kernel, and check that
nanoda rejects the proof after one bit of the data has been changed.

    lake env python3 tools/kernels.py NAME [--dir DIR] [--threads N]      (NAME: a colouring of cells.py)

It needs leanexport and nanoda_bin, on the PATH or named by the variables LEANEXPORT and NANODA.
DIR (default: .lake/kernels/NAME) holds the exported proof, about 150 MB, while the script runs.
nanoda checks with N threads (default: 1).
The memory printed is the largest resident memory; for leanexport it includes the library files.
The variable MallocSpaceEfficient makes the allocator of macOS return freed memory; other systems
ignore it.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
import cells
import make_tables

here = cells.ROOT
# definitions that nanoda prints together with the theorems
SHOWN = [f"RamseyIncrement.{name}" for name in ("ramseyNumber", "ForcesRamsey", "IsRamseyFree")]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
BIT = 1        # the bit of rowT that is changed: the colour of the core positions 0 and 1


def run(name, cmd, work, out=None):
    start = time.time()
    with open(out or work / f"{name}.log", "w") as so, open(work / f"{name}.err", "w") as se:
        p = subprocess.Popen([str(c) for c in cmd], stdout=so, stderr=se,
                             env=dict(os.environ, MallocSpaceEfficient="1"))
        _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 2 ** 10)
    print(f"{name}: exit code {p.returncode}, {time.time() - start:.0f} s, {peak:.0f} MB", flush=True)
    return p.returncode


def main():
    sys.set_int_max_str_digits(0)
    ap = argparse.ArgumentParser()
    ap.add_argument("name", choices=cells.CELLS)
    ap.add_argument("--dir", type=Path)
    ap.add_argument("--threads", type=int, default=1)
    args = ap.parse_args()
    theorems = [f"{args.name}.{x}" for x in make_tables.theorems(cells.size(args.name))]
    work = args.dir or here / ".lake" / "kernels" / args.name
    work.mkdir(parents=True, exist_ok=True)
    export, config = work / "proof.ndjson", work / "nanoda.json"
    leanexport = os.environ.get("LEANEXPORT", "leanexport")
    nanoda = os.environ.get("NANODA", "nanoda_bin")
    try:
        if run("leanexport", [leanexport, f"{args.name}.Main", "--", *theorems, *SHOWN], work, export):
            sys.exit((work / "leanexport.err").read_text()[-1000:])
        text = export.read_text()
        print(f"export: {len(text)} bytes, SHA-256 {hashlib.sha256(text.encode()).hexdigest()}")
        options = dict(
            export_file_path=str(export), permitted_axioms=AXIOMS,
            unpermitted_axiom_hard_error=True, unknown_pp_declar_hard_error=True,
            nat_extension=True, string_extension=True, num_threads=args.threads,
            pp_declars=theorems + SHOWN, pp_to_stdout=True, print_success_message=True)
        config.write_text(json.dumps(options))
        ok = run("nanoda", [nanoda, config], work) == 0
        print((work / "nanoda.log").read_text()[-6000:] + (work / "nanoda.err").read_text()[-1000:])
        if not ok:
            sys.exit("nanoda did not accept the proof")

        tables = (here / args.name / "Tables.lean").read_text(encoding="utf-8")
        value = int(re.search(r"^  rowT := (0x[0-9a-f]+)$", tables, re.M).group(1), 16)
        assert text.count(f'"{value}"') == 1
        export.write_text(text.replace(f'"{value}"', f'"{value ^ 1 << BIT}"'))
        del text
        config.write_text(json.dumps(options | dict(num_threads=1)))    # stop at the first error
        name = "nanoda, changed proof"
        bad = run(name, [nanoda, config], work) == 0
        err = (work / f"{name}.err").read_text().strip()
        if bad or "src/tc.rs" not in err:       # the type checker itself must complain
            sys.exit("the changed proof was not rejected by the type checker: " + err[-500:])
        print("the changed proof is rejected:", err[-300:])
    finally:
        export.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
