# Ramsey lower bounds: R(8,10) ≥ 349, R(8,19) ≥ 1453 and R(12,13) ≥ 1707

This repository is a record of three explicit red/blue colourings of complete graphs, with programs that check them and Lean proofs of the bounds.

| Bound | Colouring | It contains | Previous bound, listed at ramseygraphs.org |
|---|---|---|---|
| R(8,10) ≥ 349 | [graphs/r8_10_348.txt](graphs/r8_10_348.txt), 348 vertices | no red K₈ and no blue K₁₀ | [345](https://www.ramseygraphs.org/cell/8/10), F. Cremer, [arXiv:2610.12122](https://arxiv.org/abs/2610.12122) (29 December 2026) |
| R(8,19) ≥ 1453 | [graphs/r8_19_1452.txt](graphs/r8_19_1452.txt), 1452 vertices | no red K₈ and no blue K₁₉ | [1429](https://www.ramseygraphs.org/cell/8/19), B. Jang and C. J. Beisel, see below (29 December 2026) |
| R(12,13) ≥ 1707 | [graphs/r12_13_1706.txt](graphs/r12_13_1706.txt), 1706 vertices | no red K₁₂ and no blue K₁₃ | [1680](https://www.ramseygraphs.org/cell/12/13); also 1691, from a graph of W. Mitchell that was not yet checked there (30 December 2026) |

To our knowledge all three bounds are new. They have not been peer reviewed.

**File format.** A colouring of K_n is a file of n lines of n characters. Character j of line i is 1 if the edge ij is red and 0 if it is blue; the diagonal is 0. The SHA-256 values are in [graphs/SHA256SUMS](graphs/SHA256SUMS).

## The colourings

### R(8,10) and R(8,19)

Both are built from a smaller colouring with no red K₇:

- for R(8,10), a colouring of K₄₈ with no blue K₄;
- for R(8,19), the Mathon–Shearer colouring M(101) of K₂₀₄, which has no blue K₇.

Take seven copies of the smaller colouring, and an eighth copy of the vertices that lie in four disjoint blue cliques: 12 vertices in four triangles, or 24 vertices in four K₆. This gives 7·48 + 12 = 348 and 7·204 + 24 = 1452 vertices.

- The first 48 (or 204) vertices are the smaller colouring itself.
- Two copies of the same old vertex, and copies of two old vertices joined in red, are coloured by fixed tables; these are in [lean/RamseyRecords/Tables.lean](lean/RamseyRecords/Tables.lean).
- Copies of two old vertices joined in blue are always joined in blue.

Seven copies without the extra vertices were published before, and give R(8,19) ≥ 1429: by Byungkun Jang under the name heptagon gluing ([ramsey-lower-bounds/seven-copies](https://github.com/8rulerstar/ramsey-lower-bounds/tree/main/seven-copies)), and by C. J. Beisel (*A seven-copy construction and new lower bounds for two-color Ramsey numbers*, draft, [ramseygraphs.org/writeups](https://www.ramseygraphs.org/writeups)). The tables here are different ones; they leave room for the extra vertices.

### R(12,13)

The starting point is the Mathon–Shearer colouring M(797) of K₁₅₉₆, which has no monochromatic K₁₁.

- Remove 30 of its vertices. They form two red K₁₀ and one blue K₁₀.
- Add three copies of each removed vertex. A copy has the same colours as the removed vertex towards the 1566 old vertices that are left.
- Add 8 vertices joined in red to all old vertices, and 42 joined in blue to all old vertices.

This gives 1566 + 90 + 8 + 42 = 1706 vertices. The colours between two new vertices were found by a computer search: simulated annealing, then a SAT solver. The file [graphs/r12_13_1706_labels.txt](graphs/r12_13_1706_labels.txt) says for each vertex what it is; its format is explained in [check/check_1706.py](check/check_1706.py).

## How they were checked

| Colouring | Check | Program | Time |
|---|---|---|---|
| 348 vertices | no red K₈ and no blue K₁₀, by exhaustion, without using any structure | check/kclique.c | under a minute |
| 1452 vertices | no red K₈, by exhaustion, without using any structure | check/kclique.c | about a minute |
| 1452 vertices | no blue K₁₉, by a certificate that the program computes from the graph file; the argument is in its first lines | check/check_blue_1452.py | a second |
| 1706 vertices | no red K₁₂ and no blue K₁₃, by a certificate that the program computes from the graph file and the labels; the argument is in its first lines | check/check_1706.py | a few seconds |
| all three | the three bounds, proved in Lean 4 with Mathlib | lean/ and lean_r12_13/ | see below |

For the 1706-vertex colouring there has been no exhaustive search that ignores its structure.

To run the programs you need a C compiler and Python 3.10 or later:

```bash
cc -O3 -o kclique check/kclique.c
./kclique graphs/r8_10_348.txt 1 8
./kclique graphs/r8_10_348.txt 0 10
./kclique graphs/r8_19_1452.txt 1 8
python3 check/check_blue_1452.py graphs/r8_19_1452.txt
python3 check/check_1706.py
```

Each run of `kclique` should report 0 cliques, and the last two commands should end with `CHECK: PASS`.

## The Lean proofs

There are two packages, both for Lean 4.35.0 with Mathlib; to build them you need [elan](https://github.com/leanprover/elan). The proofs use only the axioms propext, Classical.choice and Quot.sound; there is no `sorry` and no `native_decide`. In both packages Export.lean prints the colourings of the theorems, and the output is identical to the files in graphs/. Audit.lean prints the theorems and their axioms. The `cmp` commands below print nothing if the colourings agree.

### R(8,10) and R(8,19)

[lean/RamseyRecords/Main.lean](lean/RamseyRecords/Main.lean) proves

```lean
theorem RamseyRecords.r8_10 : ∃ G : SimpleGraph (Fin 348),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour348 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 10

theorem RamseyRecords.r8_19 : ∃ G : SimpleGraph (Fin 1452),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour1452 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 19
```

where `colour348` and `colour1452` are the two colourings. The build needs about 4 GB of memory:

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Export.lean 348 | cmp - ../graphs/r8_10_348.txt
lake env lean --run Export.lean 1452 | cmp - ../graphs/r8_19_1452.txt
```

### R(12,13)

[lean_r12_13/R1213/Main.lean](lean_r12_13/R1213/Main.lean) proves

```lean
theorem R1213.graph_1706 : ∃ G : SimpleGraph (Fin 1706),
    (∀ i j, G.Adj i j ↔ RamseyIncrement.R1213.red i j = true) ∧
      G.CliqueFree 12 ∧ Gᶜ.CliqueFree 13

theorem RamseyIncrement.R1213.r1213_lower_bound :
    1707 ≤ RamseyIncrement.ramseyNumber 12 13
```

where `red` is the colouring and `ramseyNumber` is Tatarevic's definition, as in [r1212-1667](https://github.com/YueMa0/r1212-1667). The proof shows that M(797) has no monochromatic K₁₁ and reduces the rest to finite checks on the 140 new vertices, which Lean's kernel evaluates. The build needs about 2 GB of memory:

```bash
cd lean_r12_13
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Export.lean | cmp - ../graphs/r12_13_1706.txt
```

`KERNELS=no sh verify.sh ../graphs/r12_13_1706.txt` repeats these checks and adds controls that must fail. Without `KERNELS=no` it also checks the exported proof with nanoda, a type checker that is independent of Lean's own; nanoda accepted it.

## Credits

- The colourings M(101) and M(797) are due to Mathon (1987) and Shearer (1986).
- The seven-copy construction: Byungkun Jang and C. J. Beisel, see the references above.
- **Milos Tatarevic** ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)): five of the Lean modules in lean_r12_13/RamseyIncrement, among them the definition of `ramseyNumber` and the basic lemmas.
- **Author**: Yue Ma. The work was done with AI systems: the colourings, the programs and the Lean proofs were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.

## License

MIT; see [LICENSE](LICENSE).
