# Row 9: nine lower bounds for R(9,s)

R(9,s) is the smallest number N such that every graph with N points has 9 points that are pairwise joined, or s points that are pairwise not joined. Each line of the table stands for a graph that has no 9 pairwise joined points and no s pairwise not joined points.

| Bound | Graph | Base graph | Largest bound found elsewhere |
|---|---|---|---|
| R(9,15) ≥ 1261 | 1260 points | [35 points](drawings/B35.txt), a = 8 | [1225](https://www.ramseygraphs.org/cell/9/15), Poojan Vachharajani (1 January 2027) |
| R(9,20) ≥ 2305 | 2304 points | [64 points](drawings/B64.txt), a = 13 | [2269](https://www.ramseygraphs.org/cell/9/20), Poojan Vachharajani (1 January 2027) |
| R(9,22) ≥ 2917 | 2916 points | [81 points](drawings/B81.txt), a = 15 | [2853](https://www.ramseygraphs.org/cell/9/22), Will Mitchell (1 January 2027) |
| R(9,23) ≥ 3241 | 3240 points | [90 points](drawings/B90.txt), a = 16 | [3081](https://www.ramseygraphs.org/cell/9/23), Will Mitchell (1 January 2027) |
| R(9,24) ≥ 3565 | 3564 points | [99 points](drawings/B99.txt), a = 17 | [3373](https://www.ramseygraphs.org/cell/9/24), Will Mitchell (1 January 2027) |
| R(9,25) ≥ 3889 | 3888 points | [108 points](drawings/B108.txt), a = 18 | [3601](https://www.ramseygraphs.org/cell/9/25), Will Mitchell (1 January 2027) |
| R(9,26) ≥ 4105 | 4104 points | [114 points](drawings/B114.txt), a = 19 | [3961](https://www.ramseygraphs.org/cell/9/26), Will Mitchell (1 January 2027) |
| R(9,27) ≥ 4321 | 4320 points | [120 points](drawings/B120.txt), a = 20 | 3977, from R(9,26) ≥ [3961](https://www.ramseygraphs.org/cell/9/26), Will Mitchell, and R(9,27) ≥ R(9,26) + 16 (Xu, Shao, Radziszowski) (1 January 2027) |
| R(9,28) ≥ 4609 | 4608 points | [128 points](drawings/B128.txt), a = 21 | [4561](https://www.ramseygraphs.org/cell/9/28), Will Mitchell (1 January 2027) |

The last column is the largest bound that we found elsewhere: on the pages of [ramseygraphs.org](https://www.ramseygraphs.org), in the repository of [J. A. Liu](https://github.com/jamesal1/ramsey_records) and in the repository of [P. Vachharajani](https://github.com/pj-mathematician/ramsey-lower-bounds), on the day in brackets. All bounds are proved in Lean 4, [see below](#the-lean-proofs). The results in this folder have not been peer reviewed.

All graphs are made in the same way. Take a small graph B with n points, the *base graph*. Put its points in a fixed order. Replace every point by 36 points; the rule for this is due to J. A. Liu. Then change the colour of some pairs. The result is a graph G with 36n points. Let a be the number of points in the largest set of pairwise not joined points of B. Then

- G has no a + 7 pairwise not joined points. This is the lemma below; it has a proof by hand.
- G has no 9 pairwise joined points. This is a finite check for each base graph; a program does it in a few seconds.

So R(9, a + 7) ≥ 36n + 1.

Without the change of colours, Liu's rule gives no 9 pairwise joined points if the base graph avoids a list of 839 small patterns. Our base graphs do not avoid all of them. So before the change G has sets of 9 pairwise joined points. The change destroys all of them, and the lemma says that it costs nothing on the other side.

## The construction

**Blue and red.** We call a pair of points of G *blue* if the two points are joined in G, and *red* if they are not joined. So we want: no 9 pairwise blue points, and no a + 7 pairwise red points. In the matrices and programs of this folder 1 means blue and 0 means red.

**The base graph B** has the points 0, 1, …, n − 1. Their order is important. B must have two properties:

- B has no triangle.
- B has no *pentagram*. A pentagram consists of five points p₁ < p₂ < p₃ < p₄ < p₅ such that p₁p₃, p₁p₄, p₂p₄, p₂p₅ and p₃p₅ are joined in B. (Write the points of B on a circle, in their order. Then these five pairs are the diagonals of a pentagon.)

**The points of G.** Every point x of B is replaced by 36 points (x; s, i, t, c). Here s and t are 0 or 1, and i and c are 0, 1 or 2. We say that these points lie *over* x. The point (x; s, i, t, c) gets the number 36x + 18s + 6i + 3t + c.

**The colours over two points of B.** Let x < y be two points of B. Take a point (x; s, i, t, c) and a point (y; s′, i′, t′, c′). We need two conditions. The sums are modulo 3.

- (I) s = s′ and i′ = i + 1.
- (C) t = t′ and c′ = c + 1.

If x and y are joined in B, all these pairs are blue. If x and y are not joined in B, a pair is blue if (I) or (C) holds, or both. Otherwise it is red.

**The colours over one point of B.** Take two points (x; s, i, t, c) and (x; s′, i′, t′, c′).

- If s ≠ s′, the pair is blue.
- If s = s′ and i = i′, the pair is blue if t ≠ t′, and red if t = t′.
- If s = s′ and i < i′ (as numbers 0, 1, 2), the pair is blue if (C) holds, and red if not.

So far this is Liu's ordered six-fold lift, used twice: first with s and i, then with t and c.

**The change of colours.** Let H be a set of pairs of points of B with two properties:

- no pair in H is joined in B;
- H has no triangle: there are no three points x, y, z such that xy, xz and yz are all in H.

Let x < y be a pair in H. All pairs of points over x and y for which (I) and (C) hold at the same time become red. So over a pair of H, a pair of points is blue if exactly one of (I) and (C) holds. This is the graph G.

For the base graphs with 35, 64, 81, 90, 99, 108 and 120 points, H comes from two colours. Every point of B has one of two colours, and H consists of all pairs that have different colours and are not joined in B. Such a set H has no triangle. For the base graphs with 114 and 128 points, H is a list of pairs that was found by a computer search.

## No a + 7 pairwise red points

**Lemma.** Let a ≥ 3. Suppose that B has no a + 1 pairwise not joined points, and that H has the two properties above. Then G has no a + 7 pairwise red points.

Without H this is a result of Liu; case 1 of the proof is his argument. The proof does not use that B has no triangle and no pentagram.

**Preparation.** Let T be a set of pairwise red points of G. Let X be the set of the points of B that have a point of T over them. Two points of X are not joined in B. So the number m of points in X is at most a.

Points over the same x with different s are blue pairs. So all points of T over x have the same s. We call this number the *side* of x. Let S(x) be the set of the numbers i that occur in the points of T over x. If i is in S(x), we call the pair (x, i) a *node*. All points of T in one node have the same t, because different t would give a blue pair. So a node has one number t and a set of numbers c, and the number of points in T is the sum of the sizes of these sets. We order the nodes by x, and by i if x is the same.

Let p and q be points of T over x and y, x < y, such that (I) and (C) both hold. We call p, q a *used pair*. It is red, so xy is in H. For any other two points of T over two different points of B neither (I) nor (C) holds, because the pair is red.

If two points of T lie over the same x and have different i, then (C) does not hold for them, where the point with the smaller i comes first.

**Counting rule.** Let S₁, …, S_r be non-empty sets of numbers modulo 3. Suppose that for j < k there is no number i in S_j with i + 1 in S_k. Then |S_j| + |S_k| ≤ 3 for j < k, because S_j + 1 and S_k have no common element. So for r ≥ 2 at most one of the sets has two elements, and the others have one: the sum of the sizes is at most r + 1. For r = 1 it is at most 3.

**Case 1: there is no used pair.** Use the counting rule for the sets S(x) with x of side 0, and again for those with x of side 1. It gives an upper bound for the number N of nodes: N ≤ m + 3 if m ≥ 3, N ≤ 6 if m = 2, and N ≤ 3 if m = 1. Now use the rule in the same way for the sets of numbers c of the nodes with t = 0, in the order of the nodes, and again for the nodes with t = 1. So T has at most N + 3 points if N ≥ 3, and at most 6 points if N ≤ 2. Together: at most m + 6 points if m ≥ 3, at most 9 if m = 2, and at most 6 if m = 1. All this is at most a + 6, because m ≤ a and a ≥ 3.

**Case 2: there is a used pair.** We show that T has at most m + 6 points. We may exchange 0 and 1 in all s, or in all t; this does not change any colour.

*Step 1. If a used pair has the number t, then every node with the same t has only one number c.*

Let p, q be the used pair, over x < y. We may assume that p and q have s = 0 and t = 0. Write i_p, c_p for the numbers i, c of p, and so on. So i_q = i_p + 1 and c_q = c_p + 1. Let z be another point of T with t = 0, over the point w of B. Put u = i_z − i_p and v = c_z − c_p, modulo 3.

- w is not x and not y, and z has s = 0. Then (I) and (C) hold both or not at all, for z and p as well as for z and q. For z and p this means: u = 1 exactly if v = 1, in case w > x; and u = 2 exactly if v = 2, in case w < x. For z and q it means: u = 2 exactly if v = 2, in case w > y; and u = 0 exactly if v = 0, in case w < y. For each position of w we have two of these statements, with two different numbers. So u = v.
- w is not x and not y, and z has s = 1. Then (I) fails for z and p and for z and q. So (C) fails too. Only one number is left: v = 1 if w < x, v = 2 if x < w < y, and v = 0 if w > y. We shall use this again: c_z depends only on c_p and on the position of w.
- w = x. If i_z = i_p, then (I) holds for z and q. So (C) holds too, and c_z = c_p. This means z = p. If i_z ≠ i_p, then (I) fails for z and q. So (C) fails, and c_z ≠ c_p. Also (C) fails for z and p over the same point x. So c_z = c_p + 2 if i_z > i_p, and c_z = c_p + 1 if i_z < i_p.
- w = y. In the same way: z = q, or c_z = c_q + 2 if i_z > i_q, or c_z = c_q + 1 if i_z < i_q.

So the node of z determines c_z.

*Step 2.* For a side s let D_s be the set of all x in X that have side s and at least two numbers in S(x). *For any two points x < y in D_s there is a used pair over x and y.* Indeed S(x) + 1 and S(y) have a common element, because each of them has at least two of the three numbers. So there are points of T over x and y for which (I) holds. Their pair is red, so (C) holds too.

So any two points of D_s form a pair of H. H has no triangle. So D_s has at most two points. Let g_s be the sum of |S(x)| − 1 over all x in D_s. Then g_s ≤ 4, and the number of nodes is N = m + g₀ + g₁.

*Step 3.* Suppose that g_s ≥ 3. Then D_s has two points x < y, and |S(x)| + |S(y)| ≥ 5. So there are at least two numbers i such that i is in S(x) and i + 1 is in S(y). For each of them the points of T in the nodes (x, i) and (y, i + 1) form used pairs, as in step 2. *Suppose that two such numbers, i and k, have the same t. Then the nodes (x, i) and (x, k) have different numbers c, and T has no point with this t and the other side 1 − s.*

By step 1 each of the four nodes has one number c. If (x, i) and (x, k) had the same c, then the points in (x, k) and (y, i + 1) would satisfy (C) but not (I), and the pair would be blue. This proves the first statement. For the second one, let z be a point of T with this t and side 1 − s. By step 1 the number c_z is determined by the position of z and the number c of (x, i). It is also determined, by the same rule, by the position of z and the number c of (x, k). These two numbers c are different. This is a contradiction.

*Step 4. Suppose that g_s = 4 for one s.* Then S(x) and S(y) both have three elements, and there are used pairs for i = 0, 1 and 2. They do not all have the same t. Otherwise let c₀, c₁, c₂ be the numbers c of the nodes (x, 0), (x, 1), (x, 2). They are different by step 3. But (C) fails over the point x, so c₁ ≠ c₀ + 1 and c₂ ≠ c₀ + 1. So c₁ and c₂ are both c₀ + 2, a contradiction.

So two of the three have the same t, and the third one has the other number, t′. By step 3 all points of T with side 1 − s have t′. By step 1 all points of T over one such point of B have the same c. Suppose that D_{1−s} has two points x′ < y′. By step 2 there is a used pair over them. So (C) holds for this pair, and then it holds for all pairs of points of T over x′ and y′. Then (I) holds for all these pairs too. This is impossible, because S(x′) has two elements. So D_{1−s} has at most one point, and g_{1−s} ≤ 2. There are used pairs with t and with t′, so by step 1 every node has only one number c. So T has N = m + g₀ + g₁ ≤ m + 6 points.

*Step 5. Suppose that g₀ ≤ 3 and g₁ ≤ 3.* If there are used pairs with t = 0 and used pairs with t = 1, then T has N ≤ m + 6 points, as in step 4. Otherwise we may assume that all used pairs have t = 0. Then the nodes with t = 0 have only one number c. For the nodes with t = 1 we can use the counting rule as in case 1. So T has N + e points, where e ≤ 2, and e = 2 is only possible if there is exactly one node with t = 1.

If g₀ ≤ 2 and g₁ ≤ 2, then N + e ≤ m + 4 + 2. Now suppose that g_s = 3 for one s. By step 3 all points of T with side 1 − s have t = 1. There is no used pair with t = 1, so D_{1−s} has at most one point by step 2, and g_{1−s} ≤ 2. If g_{1−s} ≥ 1, there are at least two nodes with t = 1, so e ≤ 1 and N + e ≤ m + 3 + 2 + 1. If g_{1−s} = 0, then N + e ≤ m + 3 + 0 + 2. In all cases T has at most m + 6 ≤ a + 6 points. ∎

The condition that H has no triangle is needed. Example: B has four points and no edge, and H consists of all six pairs. Then a = 4, but G has 11 = a + 7 pairwise red points.

## No 9 pairwise blue points

This is checked by the program [check/check_drawing.cpp](check/check_drawing.cpp). Its first lines explain the method in detail. In short:

Take nine points that are pairwise blue before the change of colours, over the points x₁ ≤ x₂ ≤ … ≤ x₉ of B. Look only at their numbers i and c. Let j < k. If x_j and x_k are not joined in B, then (I) or (C) holds. So i goes up by one, or c goes up by one, from the jth to the kth point. In other words: if neither of them goes up by one, then x_j and x_k must be joined in B. So the nine pairs (i, c) tell us which of the nine places must be joined. We call this the *pattern*. It has no triangle and no pentagram, because B has none.

One may add the same number to all nine i, or to all nine c. So we may assume that the first pair is (0, 0). Then there are only 1674 possible sequences of nine pairs, and they have 828 different patterns. This reduction is Liu's, and 828 is also his number.

For each pattern the program finds all its places in B, that is, all x₁ ≤ … ≤ x₉ that are joined where the pattern says so. For each place it goes through all choices of the numbers s and t for which the nine points are pairwise blue before the change. It checks that in each case at least one of the 36 pairs becomes red.

If some of the nine points lie over the same point of B, one can choose other pairs (i, c) for these points such that the same statement is true. The program gives a rule for this choice and checks it in all cases. In our base graphs no pattern has a place in which two points are equal. So this case does not occur.

| n | edges of B | a | pairs in H | places of the 828 patterns in B | sets of 9 pairwise blue points before the change |
|---|---|---|---|---|---|
| 35 | 140 | 8 | 220 | 126 | 9072 |
| 64 | 364 | 13 | 844 | 1589 | 114408 |
| 81 | 579 | 15 | 1297 | 11493 | 827496 |
| 90 | 687 | 16 | 1690 | 14499 | 1043928 |
| 99 | 804 | 17 | 2063 | 18119 | 1304568 |
| 108 | 930 | 18 | 2466 | 22710 | 1635120 |
| 114 | 995 | 19 | 358 | 36383 | 2619576 |
| 120 | 1140 | 20 | 3066 | 42897 | 3088584 |
| 128 | 1288 | 21 | 369 | 58743 | 4229496 |

## The base graphs

**35 points.** This is the circulant graph on the numbers modulo 35 in which x and y are joined if x − y is ±1, ±7, ±11 or ±16. It is a classical graph: it has no triangle and no 9 pairwise not joined points, and R(3,9) = 36. We only had to find an order of its points without a pentagram.

**64, 81, 90, 99, 108, 114, 120 and 128 points.** These graphs were found by computer searches. They all have the same kind of structure. The points are divided into *layers*, and each layer is divided into *columns* of three or two points. The points of a column are not joined. Two columns of different layers are joined completely or not at all. Between two columns of the same layer there are at most 4 edges, and no point is joined to all points of another column of its layer.

This structure is not new. J. A. Liu has graphs of this kind with 108 points for R(3,19) and with 114 points for R(3,20): [K3_K19_n108](https://github.com/jamesal1/ramsey_records/blob/main/records/K3_K19_n108.md), [K3_K20_n114](https://github.com/jamesal1/ramsey_records/blob/main/records/K3_K20_n114.md) and the section "Six more vertices" of LOW_CHOICE.md in that repository. They have 918 and 981 edges, and our graphs with 108 and 114 points have 930 and 995 edges. So these are not the same graphs.

| n | layers | columns in the layers | points in the layers |
|---|---|---|---|
| 64 | 3 | 8, 8, 8 | 24, 24, 16 |
| 81 | 4 | 9, 9, 9, 9 | 27, 18, 18, 18 |
| 90 | 4 | 9, 9, 9, 9 | 27, 27, 18, 18 |
| 99 | 4 | 9, 9, 9, 9 | 27, 27, 27, 18 |
| 108 | 4 | 9, 9, 9, 9 | 27, 27, 27, 27 |
| 114 | 4 | 10, 10, 9, 9 | 30, 30, 27, 27 |
| 120 | 5 | 8, 8, 8, 8, 8 | 24, 24, 24, 24, 24 |
| 128 | 6 | 8, 8, 8, 8, 8, 8 | 24, 24, 24, 24, 16, 16 |

For all base graphs the order of the points was found by computer searches too.

## How to run the checks

You need Python 3.10 or later and a C++ compiler. In this folder:

```bash
sh check/run_checks.sh
python3 check/controls.py
```

`run_checks.sh` goes through the lines of [cells.txt](cells.txt). For each line it writes the graph G with [check/expand.py](check/expand.py), compares its SHA-256 value with the value in cells.txt, and runs check_drawing, which checks everything that is said above about B, a, H and the nine points. The last line must be `ALL CHECKS PASS`. This takes less than a minute on an Apple M4.

`controls.py` checks that the programs notice mistakes. The last line must be `ALL CONTROLS PASS`. For each graph it takes a pair out of H that is needed; then check_drawing must fail and print nine points, and controls.py checks that they are pairwise blue. It also adds a pair to H so that H has a triangle, gives a wrong number a, and exchanges two points of B so that there is a pentagram. It also computes the example with 11 pairwise red points at the end of the proof.

[check/plain.cpp](check/plain.cpp) is a different kind of check: an exhaustive search for a clique in the whole matrix. It does not know how the graph was made. We used it only for the smallest graph:

```bash
python3 check/expand.py drawings/B35.txt drawings/H35.txt matrix_1260.txt
c++ -O3 -std=c++17 -o plain check/plain.cpp
./plain matrix_1260.txt 1 9
./plain matrix_1260.txt 0 15 --symmetries
```

The first search finds no 9 pairwise blue points (1260 steps, 2 minutes). The second one finds no 15 pairwise red points (105 steps, 4 minutes). With `--symmetries` the program looks for symmetries of the matrix and uses them to save time. `sh check/run_checks.sh plain` runs both searches with this option.

The files:

- [cells.txt](cells.txt) has one line for each graph: s, n, a, the kind of H, and the SHA-256 value of G.
- `drawings/B<n>.txt` is the base graph with n points. The first line is n. Then there are n lines of n characters; character y of line x is 1 if x and y are joined. (We count from 0.)
- `drawings/H<n>.txt` is the set H, one pair in each line.
- `drawings/colours<n>.txt` has the two colours of the points of B, if H comes from two colours.
- expand.py writes G as a first line with the number 36n and then 36n lines of 36n characters, 1 for blue and 0 for red and on the diagonal. These files are large, so they are not stored here.

## The Lean proofs

The folder [lean](lean) has proofs of all nine bounds for Lean 4.35.0 with Mathlib; to build them you need [elan](https://github.com/leanprover/elan). The proofs use only the axioms propext, Classical.choice and Quot.sound; there is no `sorry` and no `native_decide`.

[lean/Row9/Main.lean](lean/Row9/Main.lean) has three theorems for each base graph. For n = 35 they are

```lean
theorem Row9.free35 : (graph D35).CliqueFree 9 ∧ (graph D35)ᶜ.CliqueFree 15

theorem Row9.graph9_15 : ∃ G : SimpleGraph (Fin 1260), G.CliqueFree 9 ∧ Gᶜ.CliqueFree 15

theorem Row9.row9_15 : 1261 ≤ RamseyIncrement.ramseyNumber 9 15
```

`D35` is the base graph with its order and with the set H. `graph D35` is the graph G with the same numbers 36x + 18s + 6i + 3t + c as above, and `ramseyNumber` is Tatarevic's definition. The other theorems have the same form: `free<n>`, `graph9_<s>` and `row9_<s>`.

The lemma about the pairwise red points is proved for all base graphs at once (`Row9.red_free` in [Row9/Red.lean](lean/Row9/Red.lean)), and so is the reduction of nine pairwise blue points to patterns. What is left are finite checks for each base graph: it has no a + 1 pairwise not joined points, H has no triangle, and the patterns have no bad place in it. Lean's kernel evaluates these checks. The files with the data for them (Data, Indep, Plan, Run, Blue) were written by scripts that are not in this repository. The proofs do not depend on these scripts.

**Three bounds for R(17,s).** X. Xu, Z. Xie, G. Exoo and S. P. Radziszowski proved in 2004 that R(2k − 1, l) ≥ 4·R(k, l − 1) − 3. This inequality is proved for l ≥ 5 in [Row9/Four.lean](lean/Row9/Four.lean). With it our graphs give bounds for R(17,s) in [Row9/Row17.lean](lean/Row9/Row17.lean). Three of them are larger than what we found elsewhere:

| Bound | Theorem | Largest bound found elsewhere |
|---|---|---|
| R(17,26) ≥ 15553 | `row17_26` | 14465, from R(5,17) ≥ [391](https://www.ramseygraphs.org/cell/5/17), R(17,22) ≥ [14059](https://www.ramseygraphs.org/cell/17/22), Will Mitchell, and R(17,p + q − 1) ≥ R(17,p) + R(17,q) + 15 (Xu, Xie, Radziszowski 2004) (1 January 2027) |
| R(17,27) ≥ 16417 | `row17_27` | 15841, from R(9,26) ≥ [3961](https://www.ramseygraphs.org/cell/9/26), Will Mitchell, and the same inequality (1 January 2027) |
| R(17,28) ≥ 17281 | `row17_28` | 15905, from R(9,27) ≥ 3977 (see the table for R(9,s)), and the same inequality (1 January 2027) |

**To build the proofs:** LEAN_NUM_THREADS is the number of Lean processes that run at the same time; each of them needs up to 3 GB of memory. On an Apple M4 the build took 14 minutes with three processes. Audit.lean prints the theorems and their axioms. Export.lean prints the graph `graph D<n>`; the `cmp` command prints nothing if it is the graph of this folder.

```bash
cd lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build
lake env lean Audit.lean
python3 ../check/expand.py ../drawings/B35.txt ../drawings/H35.txt ../matrix_1260.txt
lake env lean --run Export.lean 35 | cmp - ../matrix_1260.txt
```

The numbers for Export.lean are 35, 64, 81, 90, 99, 108, 114, 120 and 128. The proofs were also checked with leanchecker, which runs Lean's kernel again on the compiled files, and with nanoda, a type checker that is independent of Lean's own.

## Credits

- **The lift.** The ordered six-fold lift, the idea to use it twice, the bound a + 6 without H, and the reduction of nine pairwise joined points to 828 patterns (and 11 more for equal points) are due to **J. A. Liu**: [jamesal1/ramsey_records](https://github.com/jamesal1/ramsey_records), [proofs/ORDERED.md](https://github.com/jamesal1/ramsey_records/blob/main/proofs/ORDERED.md), version of 30 December 2026. P. Vachharajani also uses the double lift for R(9,s): [pj-mathematician/ramsey-lower-bounds](https://github.com/pj-mathematician/ramsey-lower-bounds), NOTE.md, section 4.
- **What we add** is the change of colours over a set H without triangles, the proof that it costs nothing on the red side, and the base graphs with 64 and more points. We have not found this change of colours in the public notes of these two projects that we read on 31 December 2026 and 1 January 2027.
- **The base graph with 35 points**: J. G. Kalbfleisch (1966) proved R(3,9) ≥ 36, and C. Grinstead and S. Roberts (1982) proved R(3,9) ≤ 36.
- The inequality R(k,l) ≥ R(k,l−1) + 2k − 2 for k ≥ 5: X. Xu, Z. Shao and S. P. Radziszowski, *More constructive lower bounds on classical Ramsey numbers*, SIAM Journal on Discrete Mathematics 25 (2011), 394–400, [doi:10.1137/10080868X](https://doi.org/10.1137/10080868X).
- The inequality R(2k − 1, l) ≥ 4·R(k, l − 1) − 3: X. Xu, Z. Xie, G. Exoo and S. P. Radziszowski, *Constructive lower bounds on classical multicolor Ramsey numbers*, Electronic Journal of Combinatorics 11 (2004), #R35.
- **Milos Tatarevic** ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)): five of the Lean modules in lean/RamseyIncrement, among them the definition of `ramseyNumber`.
- **Author**: Yue Ma. The work was done with AI systems: the colourings, the programs and the Lean proofs were made with Claude (Anthropic), used through Claude Code, and build on earlier work in the same project with OpenAI's Codex. Yue Ma directed the project and decides what is published.
