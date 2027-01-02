# Ramsey lower bounds: explicit colourings for R(8,10), R(8,19) and seven cells in the rows 11, 12 and nine cells in row 9

This repository is a record of nine explicit red/blue colourings of complete graphs, with programs that check them and Lean proofs of the bounds. The folder [row9](row9) adds nine bounds for R(9,s), with programs that check them and Lean proofs.

| Bound | Colouring | It contains | Previous bound, listed at ramseygraphs.org |
|---|---|---|---|
| R(8,10) ≥ 349 | [graphs/r8_10_348.txt](graphs/r8_10_348.txt), 348 vertices | no red K₈ and no blue K₁₀ | [345](https://www.ramseygraphs.org/cell/8/10), F. Cremer, [arXiv:2610.12122](https://arxiv.org/abs/2610.12122) (29 December 2026) |
| R(8,19) ≥ 1453 | [graphs/r8_19_1452.txt](graphs/r8_19_1452.txt), 1452 vertices | no red K₈ and no blue K₁₉ | [1429](https://www.ramseygraphs.org/cell/8/19), B. Jang and C. J. Beisel, see below (29 December 2026) |
| R(11,13) ≥ 1670 | [graphs/r11_13_1669.txt](graphs/r11_13_1669.txt), 1669 vertices | no red K₁₁ and no blue K₁₃ | [1653](https://www.ramseygraphs.org/cell/11/13); also 1664, by W. Mitchell, [doi:10.5281/zenodo.25734171](https://doi.org/10.5281/zenodo.25734171) (1 January 2027) |
| R(11,14) ≥ 1748 | [graphs/r11_14_1747.txt](graphs/r11_14_1747.txt), 1747 vertices | no red K₁₁ and no blue K₁₄ | [1712](https://www.ramseygraphs.org/cell/11/14); also 1724, by W. Mitchell, [doi:10.5281/zenodo.25753154](https://doi.org/10.5281/zenodo.25753154) (1 January 2027) |
| R(11,15) ≥ 1846 | [graphs/r11_15_1845.txt](graphs/r11_15_1845.txt), 1845 vertices | no red K₁₁ and no blue K₁₅ | [1789](https://www.ramseygraphs.org/cell/11/15); also 1802, by W. Mitchell, [doi:10.5281/zenodo.25734171](https://doi.org/10.5281/zenodo.25734171) (1 January 2027) |
| R(11,16) ≥ 1957 | [graphs/r11_16_1956.txt](graphs/r11_16_1956.txt), 1956 vertices | no red K₁₁ and no blue K₁₆ | [1875](https://www.ramseygraphs.org/cell/11/16); also 1921, from a graph of W. Mitchell that was not yet checked there (1 January 2027) |
| R(12,13) ≥ 1720 | [graphs/r12_13_1719.txt](graphs/r12_13_1719.txt), 1719 vertices | no red K₁₂ and no blue K₁₃ | [1680](https://www.ramseygraphs.org/cell/12/13); also 1691, from a graph of W. Mitchell that was not yet checked there (1 January 2027) |
| R(12,14) ≥ 1816 | [graphs/r12_14_1815.txt](graphs/r12_14_1815.txt), 1815 vertices | no red K₁₂ and no blue K₁₄ | [1755](https://www.ramseygraphs.org/cell/12/14); also 1767, by W. Mitchell, [doi:10.5281/zenodo.25734171](https://doi.org/10.5281/zenodo.25734171) (1 January 2027) |
| R(12,15) ≥ 1935 | [graphs/r12_15_1934.txt](graphs/r12_15_1934.txt), 1934 vertices | no red K₁₂ and no blue K₁₅ | [1852](https://www.ramseygraphs.org/cell/12/15); also 1865, by W. Mitchell, [doi:10.5281/zenodo.25734171](https://doi.org/10.5281/zenodo.25734171) (1 January 2027) |

To our knowledge the seven bounds in the rows 11 and 12 are new; for R(8,10) and R(8,19) see the note on J. A. Liu's work [below](#r810-and-r819). None of the nine has been peer reviewed. Until 1 January 2027 this repository had R(12,13) ≥ 1707, R(12,14) ≥ 1789 and R(12,15) ≥ 1885; those colourings and their proofs are in [its history](https://github.com/YueMa0/ramsey-records/tree/add0dae).

**Row 9.** The folder [row9](row9) has nine more bounds. Each of them comes from a graph that has no 9 pairwise joined points and no s pairwise not joined points.

| Bound | Graph | Base graph | Largest bound found elsewhere |
|---|---|---|---|
| R(9,15) ≥ 1261 | 1260 points | [35 points](row9/drawings/B35.txt), a = 8 | [1225](https://www.ramseygraphs.org/cell/9/15), Poojan Vachharajani (1 January 2027) |
| R(9,20) ≥ 2305 | 2304 points | [64 points](row9/drawings/B64.txt), a = 13 | [2269](https://www.ramseygraphs.org/cell/9/20), Poojan Vachharajani (1 January 2027) |
| R(9,22) ≥ 2917 | 2916 points | [81 points](row9/drawings/B81.txt), a = 15 | [2853](https://www.ramseygraphs.org/cell/9/22), Will Mitchell (1 January 2027) |
| R(9,23) ≥ 3241 | 3240 points | [90 points](row9/drawings/B90.txt), a = 16 | [3081](https://www.ramseygraphs.org/cell/9/23), Will Mitchell (1 January 2027) |
| R(9,24) ≥ 3565 | 3564 points | [99 points](row9/drawings/B99.txt), a = 17 | [3373](https://www.ramseygraphs.org/cell/9/24), Will Mitchell (1 January 2027) |
| R(9,25) ≥ 3889 | 3888 points | [108 points](row9/drawings/B108.txt), a = 18 | [3601](https://www.ramseygraphs.org/cell/9/25), Will Mitchell (1 January 2027) |
| R(9,26) ≥ 4105 | 4104 points | [114 points](row9/drawings/B114.txt), a = 19 | [3961](https://www.ramseygraphs.org/cell/9/26), Will Mitchell (1 January 2027) |
| R(9,27) ≥ 4321 | 4320 points | [120 points](row9/drawings/B120.txt), a = 20 | 3977, from R(9,26) ≥ [3961](https://www.ramseygraphs.org/cell/9/26), Will Mitchell, and R(9,27) ≥ R(9,26) + 16 (Xu, Shao, Radziszowski) (1 January 2027) |
| R(9,28) ≥ 4609 | 4608 points | [128 points](row9/drawings/B128.txt), a = 21 | [4561](https://www.ramseygraphs.org/cell/9/28), Will Mitchell (1 January 2027) |

The sections below are about the first table, except the section [Row 9](#row-9).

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

**J. A. Liu has the same two bounds**, also with seven copies and an eighth copy on four disjoint blue cliques: [R(8,10) ≥ 349](https://github.com/jamesal1/ramsey_records/blob/main/records/K8_K10_n348.md) and [R(8,19) ≥ 1453](https://github.com/jamesal1/ramsey_records/blob/main/records/K8_K19_n1452.md). The pages say that the graphs were found on 25 December 2026, and the commit that added them is dated 30 December 2026 (01:17 UTC). This repository was published on 29 December 2026 (21:48 UTC); we did not know of Liu's graphs then.

### R(11,13) to R(11,16) and R(12,13) to R(12,15)

All seven start from the Mathon–Shearer colouring M = M(797) of K₁₅₉₆, which has no monochromatic K₁₁, and from a second colouring H. Some vertices of M are removed, and new vertices are added.

| Vertices | R(11,13) | R(11,14) | R(11,15) | R(11,16) | R(12,13) | R(12,14) | R(12,15) |
|---|---|---|---|---|---|---|---|
| old vertices of M | 1568 | 1550 | 1529 | 1504 | 1552 | 1534 | 1515 |
| the vertices of H | 45 | 105 | 182 | 268 | 50 | 127 | 224 |
| two copies of a removed vertex, joined in blue | 56 | 92 | 134 | 184 | 62 | 90 | 132 |
| two copies of a removed vertex, joined in red | – | – | – | – | 6 | 14 | 10 |
| three or four copies of each of 10 removed vertices, which form a blue K₁₀ | – | – | – | – | 37 | 37 | 39 |
| vertices joined in red to all old vertices | – | – | – | – | 12 | 13 | 14 |
| all | 1669 | 1747 | 1845 | 1956 | 1719 | 1815 | 1934 |

- **H** is joined in blue to all old vertices. For R(k, 11 + t) it has no red K_k and no blue K_{t+1}:
  - 45 and 182 vertices, for R(11,13) and R(11,15): circulant colourings, found by a computer search;
  - 105 vertices, for R(11,14): five blocks of 21 vertices. Our computer search found this colouring, but it is not new: up to the names of the vertices it is the member with five blocks of the ordered 21-label block chain of Poojan Vachharajani ([4-11-105-1](https://www.ramseygraphs.org/graph/4-11-105-1), December 2026, [pj-mathematician/ramsey-lower-bounds](https://github.com/pj-mathematician/ramsey-lower-bounds));
  - 268 vertices, for R(11,16): the colouring of Alexander Russell that shows R(6,11) ≥ 269 ([AlexxRussell/ramsey-lower-bounds](https://github.com/AlexxRussell/ramsey-lower-bounds), December 2026), with the two colours exchanged;
  - 50 vertices, for R(12,13): found by a computer search;
  - 127 vertices, for R(12,14): the numbers modulo 127, where the edge xy is blue if x − y is a cube;
  - 224 vertices, for R(12,15): a Cayley graph on Z₁₆ × Z₂ × Z₇ that was found by J. A. Liu ([K5_K12_n224](https://github.com/jamesal1/ramsey_records/blob/main/records/K5_K12_n224.md); the edges of that graph are blue here).
- **A copy** of a removed vertex has the same colours as that vertex towards all old vertices.
- **The pairs of copies joined in blue** come from the twin-partition gluing theorem of W. Mitchell (December 2026, [doi:10.5281/zenodo.25281523](https://doi.org/10.5281/zenodo.25281523) and [doi:10.5281/zenodo.25520949](https://doi.org/10.5281/zenodo.25520949)): the vertices of H are divided between the two copies, that is, most of them are joined in red to one copy and in blue to the other. Each pair gains one vertex. The removed vertices must not contain a blue K_{t+1}.
- **In the three colourings for R(12,13) to R(12,15)** there are three or four copies of each vertex of a blue K₁₀, some pairs of copies joined in red, and vertices joined in red to all old vertices, as in our colourings for [R(12,12)](https://github.com/YueMa0/r1212-1667).

The colours between two new vertices were found by a computer search, a local search that counts the cliques which are too large. The files that end in `_labels.txt` say for each vertex what it is; the format is explained in [check/check_labels.cpp](check/check_labels.cpp).

## How they were checked

| Colouring | Check | Program | Time |
|---|---|---|---|
| 348 vertices | no red K₈ and no blue K₁₀, by exhaustion, without using any structure | check/kclique.c | under a minute |
| 1452 vertices | no red K₈, by exhaustion, without using any structure | check/kclique.c | about a minute |
| 1452 vertices | no blue K₁₉, by a certificate that the program computes from the graph file; the argument is in its first lines | check/check_blue_1452.py | a second |
| the other seven | no red and no blue clique of the forbidden size: the program lists all maximal cliques of new vertices; the argument is in its first lines | check/check_labels.cpp | up to half a minute |
| all nine | the nine bounds, proved in Lean 4 with Mathlib | lean/ and lean_rows_11_12/ | see below |

For the seven colourings that start from M(797) there has been no exhaustive search that ignores their structure.

To run the programs you need a C and C++ compiler and Python 3.10 or later:

```bash
cc -O3 -o kclique check/kclique.c
./kclique graphs/r8_10_348.txt 1 8
./kclique graphs/r8_10_348.txt 0 10
./kclique graphs/r8_19_1452.txt 1 8
python3 check/check_blue_1452.py graphs/r8_19_1452.txt
c++ -O3 -std=c++17 -o check_labels check/check_labels.cpp
./check_labels graphs/r11_13_1669.txt graphs/r11_13_1669_labels.txt 10 12
./check_labels graphs/r11_14_1747.txt graphs/r11_14_1747_labels.txt 10 13
./check_labels graphs/r11_15_1845.txt graphs/r11_15_1845_labels.txt 10 14
./check_labels graphs/r11_16_1956.txt graphs/r11_16_1956_labels.txt 10 15
./check_labels graphs/r12_13_1719.txt graphs/r12_13_1719_labels.txt 11 12
./check_labels graphs/r12_14_1815.txt graphs/r12_14_1815_labels.txt 11 13
./check_labels graphs/r12_15_1934.txt graphs/r12_15_1934_labels.txt 11 14
```

Each run of `kclique` should report 0 cliques; `check_blue_1452.py` and `check_labels` should end with `CHECK: PASS`.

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

### The other seven

The folder [lean_rows_11_12](lean_rows_11_12) has one module folder for each colouring, with two main theorems. For R(12,14) they are

```lean
theorem R1214.graph_1815 : ∃ G : SimpleGraph (Fin 1815),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14

theorem R1214.ramsey_lower_bound : 1816 ≤ RamseyIncrement.ramseyNumber 12 14
```

where `data.red` is the colouring and `ramseyNumber` is Tatarevic's definition, as in [r1212-1667](https://github.com/YueMa0/r1212-1667). The others have the same form:

| Theorems | They say |
|---|---|
| `R1113.graph_1669`, `R1113.ramsey_lower_bound` | 1669 vertices, no red K₁₁, no blue K₁₃; 1670 ≤ `ramseyNumber 11 13` |
| `R1114.graph_1747`, `R1114.ramsey_lower_bound` | 1747 vertices, no red K₁₁, no blue K₁₄; 1748 ≤ `ramseyNumber 11 14` |
| `R1115.graph_1845`, `R1115.ramsey_lower_bound` | 1845 vertices, no red K₁₁, no blue K₁₅; 1846 ≤ `ramseyNumber 11 15` |
| `R1116.graph_1956`, `R1116.ramsey_lower_bound` | 1956 vertices, no red K₁₁, no blue K₁₆; 1957 ≤ `ramseyNumber 11 16` |
| `R1213.graph_1719`, `R1213.ramsey_lower_bound` | 1719 vertices, no red K₁₂, no blue K₁₃; 1720 ≤ `ramseyNumber 12 13` |
| `R1214.graph_1815`, `R1214.ramsey_lower_bound` | 1815 vertices, no red K₁₂, no blue K₁₄; 1816 ≤ `ramseyNumber 12 14` |
| `R1215.graph_1934`, `R1215.ramsey_lower_bound` | 1934 vertices, no red K₁₂, no blue K₁₅; 1935 ≤ `ramseyNumber 12 15` |

The proof shows that M(797) has no monochromatic K₁₁, and reduces the rest to finite checks on the new vertices, which Lean's kernel evaluates; it also shows that H has no red clique that is too large.

LEAN_NUM_THREADS is the number of Lean processes that run at the same time; each of them needs up to 3 GB of memory. On an Apple M4 the build took 58 minutes with two processes; the computer was doing other work at the same time.

```bash
cd lean_rows_11_12
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
lake env lean --run Export.lean R1113 | cmp - ../graphs/r11_13_1669.txt
lake env lean --run Export.lean R1114 | cmp - ../graphs/r11_14_1747.txt
lake env lean --run Export.lean R1115 | cmp - ../graphs/r11_15_1845.txt
lake env lean --run Export.lean R1116 | cmp - ../graphs/r11_16_1956.txt
lake env lean --run Export.lean R1213 | cmp - ../graphs/r12_13_1719.txt
lake env lean --run Export.lean R1214 | cmp - ../graphs/r12_14_1815.txt
lake env lean --run Export.lean R1215 | cmp - ../graphs/r12_15_1934.txt
```

`KERNELS=no sh verify.sh` repeats these checks and adds controls that must fail. Without `KERNELS=no` it also checks the exported proofs with nanoda, a type checker that is independent of Lean's own; nanoda accepted them.

## Row 9

The details are in [row9/README.md](row9/README.md). In short:

- Each graph has 36n points and is made from a small *base graph* with n points (35 to 128). Every point of the base graph is replaced by 36 points. The rule for this is the ordered six-fold lift of J. A. Liu ([proofs/ORDERED.md](https://github.com/jamesal1/ramsey_records/blob/main/proofs/ORDERED.md)), used twice.
- After this step there can still be sets of 9 pairwise joined points. Then certain pairs of points are changed from joined to not joined. This destroys all these sets, and it does not change the bound for sets of pairwise not joined points. The README has a proof of this last statement.
- The base graphs are in [row9/drawings](row9/drawings). A program writes the large graphs. In the files of this folder 1 means joined and 0 means not joined.
- The Lean proofs of all nine bounds are in [row9/lean](row9/lean).

The checks that do not need Lean take less than a minute:

```bash
sh row9/check/run_checks.sh
python3 row9/check/controls.py
```

They must end with `ALL CHECKS PASS` and `ALL CONTROLS PASS`.

## Credits

- The colourings M(101) and M(797) are due to Mathon (1987) and Shearer (1986).
- The seven-copy construction: Byungkun Jang and C. J. Beisel, see the references above.
- The twin-partition gluing theorem: W. Mitchell, see the references above. It continues work of Xu Xiaodong, Xie Zheng and S. P. Radziszowski on gluing two colourings (J. Graph Theory 47, 2004, [doi:10.1002/jgt.20038](https://doi.org/10.1002/jgt.20038)). The earlier graphs in the table for the rows 11 and 12 are Mitchell's too.
- The bound R(4,12) ≥ 128, which the colouring of K₁₂₇ shows, is due to Su Wenlong, Luo Haipeng and Li Qiao (Chinese Science Bulletin 43, 1998, 528).
- The colouring of K₁₀₅ and the bound R(4,11) ≥ 106: Poojan Vachharajani, see the references above. According to that repository, the 21-label block occurs already in a graph with 147 vertices of A. Nagda, P. Raghavan and A. Thakurta ([arXiv:2603.09172](https://arxiv.org/abs/2603.09172)), and the chain continues the ordered lifts of J. A. Liu.
- The bound R(5,11) ≥ 183, which the colouring of K₁₈₂ shows, is due to E. Kuznetsov ([5-11-182-1](https://www.ramseygraphs.org/graph/5-11-182-1), 2016).
- The colouring of K₂₆₈: Alexander Russell, [AlexxRussell/ramsey-lower-bounds](https://github.com/AlexxRussell/ramsey-lower-bounds), under the MIT license. It is contained in graphs/r11_16_1956.txt (the allblue vertices) and in lean_rows_11_12/R1116, with the colours exchanged.
- The colouring of K₂₂₄: J. A. Liu, [jamesal1/ramsey_records](https://github.com/jamesal1/ramsey_records), under the Apache License 2.0. It is contained in graphs/r12_15_1934.txt (the allblue vertices) and in lean_rows_11_12/R1215; the edges of Liu's graph are blue here.
- **Milos Tatarevic** ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)): five of the Lean modules in the folder RamseyIncrement of lean_rows_11_12, among them the definition of `ramseyNumber` and the basic lemmas.
- Row 9: the lift, its use twice in a row and the reduction of nine joined points to small patterns are due to J. A. Liu. The other credits for this row are in [row9/README.md](row9/README.md#credits).
- **Author**: Yue Ma. The work was done with AI systems: the colourings, the programs and the Lean proofs were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.

## License

MIT; see [LICENSE](LICENSE). For the colouring of K₂₂₄ see [LICENSE-Apache-2.0](LICENSE-Apache-2.0), and for the colouring of K₂₆₈ see [LICENSE-MIT-Russell](LICENSE-MIT-Russell).
