# Ramsey lower bounds: R(8,10) ≥ 349, R(8,19) ≥ 1453, R(12,13) ≥ 1707, R(12,14) ≥ 1789 and R(12,15) ≥ 1885

This repository is a record of five explicit red/blue colourings of complete graphs, with programs that check them and Lean proofs of the bounds.

| Bound | Colouring | It contains | Previous bound, listed at ramseygraphs.org |
|---|---|---|---|
| R(8,10) ≥ 349 | [graphs/r8_10_348.txt](graphs/r8_10_348.txt), 348 vertices | no red K₈ and no blue K₁₀ | [345](https://www.ramseygraphs.org/cell/8/10), F. Cremer, [arXiv:2610.12122](https://arxiv.org/abs/2610.12122) (29 December 2026) |
| R(8,19) ≥ 1453 | [graphs/r8_19_1452.txt](graphs/r8_19_1452.txt), 1452 vertices | no red K₈ and no blue K₁₉ | [1429](https://www.ramseygraphs.org/cell/8/19), B. Jang and C. J. Beisel, see below (29 December 2026) |
| R(12,13) ≥ 1707 | [graphs/r12_13_1706.txt](graphs/r12_13_1706.txt), 1706 vertices | no red K₁₂ and no blue K₁₃ | [1680](https://www.ramseygraphs.org/cell/12/13); also 1691, from a graph of W. Mitchell that was not yet checked there (30 December 2026) |
| R(12,14) ≥ 1789 | [graphs/r12_14_1788.txt](graphs/r12_14_1788.txt), 1788 vertices | no red K₁₂ and no blue K₁₄ | [1755](https://www.ramseygraphs.org/cell/12/14); also 1767, by W. Mitchell, [doi:10.5281/zenodo.25734171](https://doi.org/10.5281/zenodo.25734171) (31 December 2026) |
| R(12,15) ≥ 1885 | [graphs/r12_15_1884.txt](graphs/r12_15_1884.txt), 1884 vertices | no red K₁₂ and no blue K₁₅ | [1852](https://www.ramseygraphs.org/cell/12/15); also 1865, by W. Mitchell in the same record (31 December 2026) |

To our knowledge all five bounds are new. They have not been peer reviewed.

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

### R(12,14) and R(12,15)

Both start from M(797) too, and from a second colouring H without a red K₁₂:

- for R(12,14), H is the colouring of K₁₂₇ on the numbers modulo 127 in which the edge xy is blue if x − y is a cube; it has no blue K₄;
- for R(12,15), H is a colouring of K₂₂₄ without a blue K₅, a Cayley graph on Z₁₆ × Z₂ × Z₇ that was found by J. A. Liu ([K5_K12_n224](https://github.com/jamesal1/ramsey_records/blob/main/records/K5_K12_n224.md); the edges of that graph are blue here).

The vertices of H are joined in blue to all old vertices of M(797).

| Vertices | R(12,14) | R(12,15) |
|---|---|---|
| old vertices of M(797) | 1554 | 1556 |
| the vertices of H | 127 | 224 |
| two copies of each of 32, or 30, removed vertices of M(797) | 64 | 60 |
| three copies of each of 10 removed vertices, which form a blue K₁₀ | 30 | 30 |
| vertices joined in red to all old vertices | 13 | 14 |
| all | 1788 | 1884 |

The pairs of copies come from a theorem of Xu, Xie and Radziszowski (2004): if M(797) and H contain the same colouring on p vertices, then p vertices can be added, one for each vertex x of the common part. The new vertex has the colours of x towards M(797) and the colours of the corresponding vertex of H towards H. In the label files both x and the new vertex are copies of x. We use common parts with 24 and 27 vertices; the other 8 and 3 pairs do not come from the theorem.

The colours between two new vertices follow rules for the most part. A SAT solver found the rest and changed some of the others; it made room for the last 8 pairs of the first colouring, and for the last 3 pairs and the 14 vertices joined in red of the second. The files [graphs/r12_14_1788_labels.txt](graphs/r12_14_1788_labels.txt) and [graphs/r12_15_1884_labels.txt](graphs/r12_15_1884_labels.txt) have the same format as the one for R(12,13). The allblue vertices are those of H, in the order 0, …, 126 or in the order of Liu's page.

## How they were checked

| Colouring | Check | Program | Time |
|---|---|---|---|
| 348 vertices | no red K₈ and no blue K₁₀, by exhaustion, without using any structure | check/kclique.c | under a minute |
| 1452 vertices | no red K₈, by exhaustion, without using any structure | check/kclique.c | about a minute |
| 1452 vertices | no blue K₁₉, by a certificate that the program computes from the graph file; the argument is in its first lines | check/check_blue_1452.py | a second |
| 1706 vertices | no red K₁₂ and no blue K₁₃, by a certificate that the program computes from the graph file and the labels; the argument is in its first lines | check/check_1706.py | a few seconds |
| 1706, 1788 and 1884 vertices | no red K₁₂ and no blue K₁₃, K₁₄ or K₁₅: the program lists all maximal cliques of new vertices; the argument is in its first lines | check/check_labels.cpp | 1, 2 and 20 seconds |
| all five | the five bounds, proved in Lean 4 with Mathlib | lean/, lean_r12_13/ and lean_r12_14_15/ | see below |

For the colourings with 1706, 1788 and 1884 vertices there has been no exhaustive search that ignores their structure.

To run the programs you need a C and C++ compiler and Python 3.10 or later:

```bash
cc -O3 -o kclique check/kclique.c
./kclique graphs/r8_10_348.txt 1 8
./kclique graphs/r8_10_348.txt 0 10
./kclique graphs/r8_19_1452.txt 1 8
python3 check/check_blue_1452.py graphs/r8_19_1452.txt
python3 check/check_1706.py
c++ -O3 -std=c++17 -o check_labels check/check_labels.cpp
./check_labels graphs/r12_13_1706.txt graphs/r12_13_1706_labels.txt 11 12
./check_labels graphs/r12_14_1788.txt graphs/r12_14_1788_labels.txt 11 13
./check_labels graphs/r12_15_1884.txt graphs/r12_15_1884_labels.txt 11 14
```

Each run of `kclique` should report 0 cliques, and the two Python programs and `check_labels` should end with `CHECK: PASS`.

## The Lean proofs

There are three packages, all for Lean 4.35.0 with Mathlib; to build them you need [elan](https://github.com/leanprover/elan). The proofs use only the axioms propext, Classical.choice and Quot.sound; there is no `sorry` and no `native_decide`. In all packages Export.lean prints the colourings of the theorems, and the output is identical to the files in graphs/. Audit.lean prints the theorems and their axioms. The `cmp` commands below print nothing if the colourings agree.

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

### R(12,14) and R(12,15)

[lean_r12_14_15/R1214/Main.lean](lean_r12_14_15/R1214/Main.lean) and [lean_r12_14_15/R1215/Main.lean](lean_r12_14_15/R1215/Main.lean) prove

```lean
theorem R1214.graph_1788 : ∃ G : SimpleGraph (Fin 1788),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14

theorem R1214.ramsey_lower_bound : 1789 ≤ RamseyIncrement.ramseyNumber 12 14

theorem R1215.graph_1884 : ∃ G : SimpleGraph (Fin 1884),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree 12 ∧ Gᶜ.CliqueFree 15

theorem R1215.ramsey_lower_bound : 1885 ≤ RamseyIncrement.ramseyNumber 12 15
```

where `data.red` is the colouring, `R1214.data` or `R1215.data`. As for R(12,13), the proof shows that M(797) has no monochromatic K₁₁ and reduces the rest to finite checks on the new vertices; it also shows that H has no red K₁₂. The build needs about 3 GB of memory and takes about 10 minutes in one thread:

```bash
cd lean_r12_14_15
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Export.lean R1214 | cmp - ../graphs/r12_14_1788.txt
lake env lean --run Export.lean R1215 | cmp - ../graphs/r12_15_1884.txt
```

`KERNELS=no sh verify.sh` repeats these checks and adds controls that must fail. Without `KERNELS=no` it also checks the exported proofs with nanoda; nanoda accepted both.

## Credits

- The colourings M(101) and M(797) are due to Mathon (1987) and Shearer (1986).
- The seven-copy construction: Byungkun Jang and C. J. Beisel, see the references above.
- The theorem on two colourings with a common part: Xu Xiaodong, Xie Zheng and S. P. Radziszowski (J. Graph Theory 47, 2004, [doi:10.1002/jgt.20038](https://doi.org/10.1002/jgt.20038)). W. Mitchell's earlier bounds for R(12,13), R(12,14) and R(12,15) come from glued graphs too; the record names the theorems.
- The bound R(4,12) ≥ 128, which the colouring of K₁₂₇ shows, is due to Su Wenlong, Luo Haipeng and Li Qiao (Chinese Science Bulletin 43, 1998, 528).
- The colouring of K₂₂₄: J. A. Liu, [jamesal1/ramsey_records](https://github.com/jamesal1/ramsey_records), under the Apache License 2.0. It is contained in graphs/r12_15_1884.txt (the allblue vertices) and in lean_r12_14_15/R1215/Block.lean; the edges of Liu's graph are blue here.
- **Milos Tatarevic** ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)): five of the Lean modules in the folders RamseyIncrement of lean_r12_13 and lean_r12_14_15, among them the definition of `ramseyNumber` and the basic lemmas.
- **Author**: Yue Ma. The work was done with AI systems: the colourings, the programs and the Lean proofs were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.

## License

MIT; see [LICENSE](LICENSE). For the colouring of K₂₂₄ see [LICENSE-Apache-2.0](LICENSE-Apache-2.0).
