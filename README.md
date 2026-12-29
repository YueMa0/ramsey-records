# Ramsey lower bounds: R(8,10) ≥ 349 and R(8,19) ≥ 1453

This repository is a record of two explicit red/blue colourings of complete graphs, with programs that check them and a Lean proof of both bounds.

| Bound | Colouring | It contains | Previous bound (listed at ramseygraphs.org on 29 December 2026) |
|---|---|---|---|
| R(8,10) ≥ 349 | [graphs/r8_10_348.txt](graphs/r8_10_348.txt), 348 vertices | no red K₈ and no blue K₁₀ | [345](https://www.ramseygraphs.org/cell/8/10), F. Cremer, [arXiv:2610.12122](https://arxiv.org/abs/2610.12122) |
| R(8,19) ≥ 1453 | [graphs/r8_19_1452.txt](graphs/r8_19_1452.txt), 1452 vertices | no red K₈ and no blue K₁₉ | [1429](https://www.ramseygraphs.org/cell/8/19), B. Jang and C. J. Beisel, see below |

To our knowledge both bounds are new. They have not been peer reviewed.

**File format.** A colouring of K_n is a file of n lines of n characters. Character j of line i is 1 if the edge ij is red and 0 if it is blue; the diagonal is 0. The SHA-256 values are in [graphs/SHA256SUMS](graphs/SHA256SUMS).

## The colourings

Both are built from a smaller colouring with no red K₇:

- for R(8,10), a colouring of K₄₈ with no blue K₄;
- for R(8,19), the Mathon–Shearer colouring M(101) of K₂₀₄, which has no blue K₇.

Take seven copies of the smaller colouring, and an eighth copy of the vertices that lie in four disjoint blue cliques: 12 vertices in four triangles, or 24 vertices in four K₆. This gives 7·48 + 12 = 348 and 7·204 + 24 = 1452 vertices.

- The first 48 (or 204) vertices are the smaller colouring itself.
- Two copies of the same old vertex, and copies of two old vertices joined in red, are coloured by fixed tables; these are in [lean/RamseyRecords/Tables.lean](lean/RamseyRecords/Tables.lean).
- Copies of two old vertices joined in blue are always joined in blue.

Seven copies without the extra vertices were published before, and give R(8,19) ≥ 1429: by Byungkun Jang under the name heptagon gluing ([ramsey-lower-bounds/seven-copies](https://github.com/8rulerstar/ramsey-lower-bounds/tree/main/seven-copies)), and by C. J. Beisel (*A seven-copy construction and new lower bounds for two-color Ramsey numbers*, draft, [ramseygraphs.org/writeups](https://www.ramseygraphs.org/writeups)). The tables here are different ones; they leave room for the extra vertices.

## How they were checked

| Colouring | Check | Program | Time |
|---|---|---|---|
| 348 vertices | no red K₈ and no blue K₁₀, by exhaustion, without using any structure | check/kclique.c | under a minute |
| 1452 vertices | no red K₈, by exhaustion, without using any structure | check/kclique.c | about a minute |
| 1452 vertices | no blue K₁₉, by a certificate that the program computes from the graph file; the argument is in its first lines | check/check_blue_1452.py | a second |
| both | both bounds, proved in Lean 4 with Mathlib | lean/ | a few minutes |

To run the first three you need a C compiler and Python 3.10 or later:

```bash
cc -O3 -o kclique check/kclique.c
./kclique graphs/r8_10_348.txt 1 8
./kclique graphs/r8_10_348.txt 0 10
./kclique graphs/r8_19_1452.txt 1 8
python3 check/check_blue_1452.py graphs/r8_19_1452.txt
```

Each run of `kclique` should report 0 cliques, and the last command should end with `CHECK: PASS`.

## The Lean proof

[lean/RamseyRecords/Main.lean](lean/RamseyRecords/Main.lean) proves, in Lean 4.35.0 with Mathlib,

```lean
theorem RamseyRecords.r8_10 : ∃ G : SimpleGraph (Fin 348),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour348 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 10

theorem RamseyRecords.r8_19 : ∃ G : SimpleGraph (Fin 1452),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour1452 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 19
```

`colour348` and `colour1452` are the two colourings in this repository: Export.lean prints them, and the output is identical to the files. The proof uses only the axioms propext, Classical.choice and Quot.sound; there is no `sorry` and no `native_decide`.

To build it you need [elan](https://github.com/leanprover/elan) and about 4 GB of memory:

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Export.lean 348 | cmp - ../graphs/r8_10_348.txt
lake env lean --run Export.lean 1452 | cmp - ../graphs/r8_19_1452.txt
```

Audit.lean prints the two theorems and their axioms. The last two commands print nothing if the colourings agree.

## Credits

- The colouring M(101) is due to Mathon (1987) and Shearer (1986).
- The seven-copy construction: Byungkun Jang and C. J. Beisel, see the references above.
- **Author**: Yue Ma. The work was done with AI systems: the colourings, the programs and the Lean proof were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.

## License

MIT; see [LICENSE](LICENSE).
