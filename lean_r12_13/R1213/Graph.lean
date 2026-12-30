/-
R(12,13) ≥ 1707: the graph on 1706 vertices.
-/
module

public import RamseyIncrement.R1212.Mathon
public import R1213.PaleyClique
public import R1213.Core

@[expose] public section

/-!
# The graph

`Σ` is a set of 30 vertices of the Mathon graph `M(797)`.  The vertices `0, …, 1565` of the graph
are the vertices of `M(797)` outside `Σ`, in increasing order, and the vertices `1566, …, 1705` are
the core.  Red edges:

* between two vertices below `1566`: as in `M(797)`;
* between core vertex `1566 + i` and `v < 1566`: as given by the type `vt i`.  A copy of sigma
  vertex `t` (`vt i = t < 30`) has the colour towards `v` that this sigma vertex has in `M(797)`.  A
  constant vertex is red (`vt i = 30`) or blue (`vt i = 31`) to all vertices below `1566`;
* between two core vertices: as in the table `rowR`.

`red` is the whole graph as a program on natural numbers, and `Export.lean` prints it.
-/

namespace RamseyIncrement
namespace R1213

open R1212 R1212.MV

/-! ## `M(797)` on the numbers `0, …, 1595` -/

/-- The vertex of `M(797)` with number `k`: `A_x` is `x`, `B_x` is `797 + x`, `a` is `1594` and `b`
is `1595`. -/
def mvOf (k : ℕ) : MV :=
  if k < 797 then A (k : F) else if k < 1594 then B ((k - 797 : ℕ) : F)
  else if k = 1594 then a else b

/-- The number of a vertex of `M(797)`. -/
def num : MV → ℕ
  | .inl x => x.val
  | .inr (.inl y) => 797 + y.val
  | .inr (.inr false) => 1594
  | .inr (.inr true) => 1595

theorem num_mvOf {k : ℕ} (hk : k < 1596) : num (mvOf k) = k := by
  unfold mvOf
  split_ifs with h1 h2 h3
  · exact ZMod.val_natCast_of_lt h1
  · show 797 + ((k - 797 : ℕ) : F).val = k
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · exact h3.symm
  · show 1595 = k
    omega

theorem mvOf_inj {k l : ℕ} (hk : k < 1596) (hl : l < 1596) (h : mvOf k = mvOf l) : k = l := by
  rw [← num_mvOf hk, h, num_mvOf hl]

/-- Red edges of `M(797)`, by numbers. -/
def mathonB (k l : ℕ) : Bool :=
  if k < 797 then
    if l < 797 then isSq ((k + 797 - l) % 797)
    else if l < 1594 then k != l - 797 && !isSq ((k + 797 - (l - 797)) % 797)
    else l == 1594
  else if k < 1594 then
    if l < 797 then l != k - 797 && !isSq ((l + 797 - (k - 797)) % 797)
    else if l < 1594 then isSq ((k - 797 + 797 - (l - 797)) % 797)
    else l == 1595
  else if k = 1594 then decide (l < 797)
  else decide (797 ≤ l ∧ l < 1594)

theorem nonsquare_sub {x y : ℕ} (hx : x < 797) (hy : y < 797) :
    (x != y && !isSq ((x + 797 - y) % 797)) = true ↔
      (x : F) ≠ (y : F) ∧ ¬IsSquare ((x : F) - (y : F)) := by
  have hne : (x : F) ≠ (y : F) ↔ x ≠ y := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at this
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, isSq_sub hy, hne,
    isSquare_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rintro (h0 | h0)
    · exact hne.2 h (sub_eq_zero.1 h0)
    · exact h' h0
  · rintro ⟨h, h'⟩
    exact ⟨h, fun h0 ↦ h' (Or.inr h0)⟩

theorem mvOf_A {k : ℕ} (h : k < 797) : mvOf k = A (k : F) := ite_eq_left h

theorem mvOf_B {k : ℕ} (h : ¬k < 797) (h' : k < 1594) : mvOf k = B ((k - 797 : ℕ) : F) := by
  rw [mvOf, ite_eq_right h, ite_eq_left h']

theorem mathonB_iff {k l : ℕ} (hk : k < 1596) (hl : l < 1596) :
    mathonB k l = true ↔ mathon.Adj (mvOf k) (mvOf l) := by
  by_cases k1 : k < 797
  · rw [mvOf_A k1, mathonB, ite_eq_left k1]
    by_cases l1 : l < 797
    · rw [mvOf_A l1, ite_eq_left l1]
      exact isSq_sub l1
    by_cases l2 : l < 1594
    · rw [mvOf_B l1 l2, ite_eq_right l1, ite_eq_left l2]
      exact nonsquare_sub k1 (by omega)
    obtain rfl | rfl : l = 1594 ∨ l = 1595 := by omega
    · exact iff_of_true rfl trivial
    · exact iff_of_false Bool.false_ne_true id
  by_cases k2 : k < 1594
  · rw [mvOf_B k1 k2, mathonB, ite_eq_right k1, ite_eq_left k2]
    by_cases l1 : l < 797
    · rw [mvOf_A l1, ite_eq_left l1]
      exact nonsquare_sub l1 (by omega)
    by_cases l2 : l < 1594
    · rw [mvOf_B l1 l2, ite_eq_right l1, ite_eq_left l2]
      exact isSq_sub (by omega)
    obtain rfl | rfl : l = 1594 ∨ l = 1595 := by omega
    · exact iff_of_false Bool.false_ne_true id
    · exact iff_of_true rfl trivial
  obtain rfl | rfl : k = 1594 ∨ k = 1595 := by omega
  · show decide (l < 797) = true ↔ mathon.Adj a _
    rw [decide_eq_true_iff]
    by_cases l1 : l < 797
    · rw [mvOf_A l1]
      exact iff_of_true l1 trivial
    by_cases l2 : l < 1594
    · rw [mvOf_B l1 l2]
      exact iff_of_false l1 id
    obtain rfl | rfl : l = 1594 ∨ l = 1595 := by omega
    · exact iff_of_false l1 id
    · exact iff_of_false l1 id
  · show decide (797 ≤ l ∧ l < 1594) = true ↔ mathon.Adj b _
    rw [decide_eq_true_iff]
    by_cases l1 : l < 797
    · rw [mvOf_A l1]
      exact iff_of_false (by omega) id
    by_cases l2 : l < 1594
    · rw [mvOf_B l1 l2]
      exact iff_of_true (by omega) trivial
    obtain rfl | rfl : l = 1594 ∨ l = 1595 := by omega
    · exact iff_of_false (by omega) id
    · exact iff_of_false (by omega) id

theorem mathonB_symm {k l : ℕ} (hk : k < 1596) (hl : l < 1596) : mathonB k l = mathonB l k := by
  rw [Bool.eq_iff_iff, mathonB_iff hk hl, mathonB_iff hl hk]
  exact mathon.adj_comm _ _

theorem mathonB_irrefl {k : ℕ} (hk : k < 1596) : mathonB k k = false := by
  rw [Bool.eq_false_iff, ne_eq, mathonB_iff hk hk]
  exact mathon.loopless.irrefl _

/-! ## `Σ` and the vertices outside it -/

/-- The numbers of the sigma vertices, increasing. -/
def sigNums : List ℕ :=
  [0, 1, 10, 16, 25, 49, 68, 80, 103, 161, 170, 216, 217, 306, 365, 377, 666, 673, 702, 704,
   803, 822, 837, 932, 1012, 1202, 1230, 1502, 1526, 1594]

/-- The number of sigma vertex `t < 30`. -/
def sigNum (t : ℕ) : ℕ := sigNums.getD t 0

/-- For each sigma vertex, how many smaller numbers are not in `Σ`. -/
def shifts : List ℕ :=
  [0, 0, 8, 13, 21, 44, 62, 73, 95, 152, 160, 205, 205, 293, 351, 362, 650, 656, 684, 685, 783,
   801, 815, 909, 988, 1177, 1204, 1475, 1498, 1565]

/-- The numbers that are not in `Σ` are `skip 0 < skip 1 < … < skip 1565`: `skip v` is `v` plus the
number of sigma vertices before it. -/
def skip (v : ℕ) : ℕ := v + shifts.countP fun s ↦ decide (s ≤ v)

theorem skip_lt {v : ℕ} (hv : v < 1566) : skip v < 1596 := by
  have h : shifts.countP (fun s ↦ decide (s ≤ v)) ≤ 30 := List.countP_le_length
  unfold skip
  omega

theorem count_mono {v w : ℕ} (h : v ≤ w) :
    shifts.countP (fun s ↦ decide (s ≤ v)) ≤ shifts.countP fun s ↦ decide (s ≤ w) :=
  List.countP_mono_left fun s _ hs ↦ by
    rw [decide_eq_true_iff] at hs ⊢
    omega

theorem skip_inj {v w : ℕ} (h : skip v = skip w) : v = w := by
  unfold skip at h
  rcases Nat.le_total v w with hvw | hvw <;> have := count_mono hvw <;> omega

theorem shifts_spec : ∀ t < 30, sigNum t = shifts.getD t 0 + t ∧
    t < shifts.countP (fun s ↦ decide (s ≤ shifts.getD t 0)) ∧
    shifts.countP (fun s ↦ decide (s < shifts.getD t 0)) ≤ t := by decide +kernel

theorem skip_ne {v t : ℕ} (ht : t < 30) : skip v ≠ sigNum t := by
  obtain ⟨h1, h2, h3⟩ := shifts_spec t ht
  intro h
  unfold skip at h
  by_cases hv : shifts.getD t 0 ≤ v
  · have := count_mono hv
    omega
  · have : shifts.countP (fun s ↦ decide (s ≤ v)) ≤
        shifts.countP fun s ↦ decide (s < shifts.getD t 0) :=
      List.countP_mono_left fun s _ hs ↦ by
        rw [decide_eq_true_iff] at hs ⊢
        omega
    omega

theorem sigNum_lt : ∀ t < 30, sigNum t < 1596 := by decide +kernel

theorem sigNum_inj : ∀ p < 30, ∀ q < 30, sigNum p = sigNum q → p = q := by decide +kernel

/-- The table `sigR` is `M(797)` on `Σ`. -/
theorem sigR_spec : ∀ p < 30, ∀ q < 30,
    (sigR p).testBit q = mathonB (sigNum p) (sigNum q) := by decide +kernel

theorem vt_lt : ∀ i < 140, vt i < 32 := by decide +kernel

/-! ## The graph -/

/-- Red edges between a core vertex of type `t` and the vertex of `M(797)` with number `k`. -/
def typeB (t k : ℕ) : Bool := if t < 30 then mathonB (sigNum t) k else t == 30

/-- The red edges. -/
def red (i j : ℕ) : Bool :=
  if i < 1566 then
    if j < 1566 then mathonB (skip i) (skip j) else typeB (vt (j - 1566)) (skip i)
  else if j < 1566 then typeB (vt (i - 1566)) (skip j)
  else i != j && (rowR (i - 1566)).testBit (j - 1566)

theorem red_symm {i j : ℕ} (hi : i < 1706) (hj : j < 1706) : red i j = red j i := by
  by_cases h1 : i < 1566 <;> by_cases h2 : j < 1566 <;> simp only [red, h1, h2, ↓reduceIte]
  · exact mathonB_symm (skip_lt h1) (skip_lt h2)
  · rw [bne_comm, rowR_symm _ (by omega) _ (by omega)]

theorem red_irrefl {i : ℕ} : red i i = false := by
  by_cases h : i < 1566
  · simp only [red, h, ↓reduceIte]
    exact mathonB_irrefl (skip_lt h)
  · simp [red, h]

/-- The graph on 1706 vertices; red edges are graph edges. -/
def graph : SimpleGraph (Fin 1706) where
  Adj i j := red i.val j.val = true
  symm := ⟨fun i j h ↦ (red_symm j.isLt i.isLt).trans h⟩
  loopless := ⟨fun _ h ↦ Bool.false_ne_true (red_irrefl.symm.trans h)⟩

theorem graph_adj (i j : Fin 1706) : graph.Adj i j ↔ red i.val j.val = true := Iff.rfl

/-! ## The definition, read back -/

/-- The core position of a vertex `x ≥ 1566`. -/
def pos (x : Fin 1706) : ℕ := x.val - 1566

/-- The vertex of `M(797)` that a vertex `x < 1566` is. -/
def toMV (x : Fin 1706) : MV := mvOf (skip x.val)

/-- The vertex of `M(797)` that a copy of sigma vertex `t` copies. -/
def sigV (t : ℕ) : MV := mvOf (sigNum t)

variable {x y : Fin 1706}

theorem pos_lt (x : Fin 1706) : pos x < 140 := by
  have := x.isLt
  unfold pos
  omega

theorem pos_inj (hx : ¬x.val < 1566) (hy : ¬y.val < 1566) (h : pos x = pos y) : x = y := by
  unfold pos at h
  exact Fin.ext (by omega)

theorem toMV_inj (hx : x.val < 1566) (hy : y.val < 1566) (h : toMV x = toMV y) : x = y :=
  Fin.ext (skip_inj (mvOf_inj (skip_lt hx) (skip_lt hy) h))

theorem sigV_inj {p q : ℕ} (hp : p < 30) (hq : q < 30) (h : sigV p = sigV q) : p = q :=
  sigNum_inj p hp q hq (mvOf_inj (sigNum_lt p hp) (sigNum_lt q hq) h)

theorem sigV_ne_toMV {t : ℕ} (ht : t < 30) (hx : x.val < 1566) : sigV t ≠ toMV x := fun h ↦
  skip_ne ht (mvOf_inj (sigNum_lt t ht) (skip_lt hx) h).symm

/-- Outside the core, the graph is `M(797)`. -/
theorem adj_out (hx : x.val < 1566) (hy : y.val < 1566) :
    graph.Adj x y ↔ mathon.Adj (toMV x) (toMV y) := by
  rw [graph_adj, red]
  simp only [hx, hy, ↓reduceIte]
  exact mathonB_iff (skip_lt hx) (skip_lt hy)

/-- Inside the core, the graph is the core table. -/
theorem adj_core (hx : ¬x.val < 1566) (hy : ¬y.val < 1566) (hxy : x ≠ y) :
    graph.Adj x y ↔ (rowR (pos x)).testBit (pos y) = true := by
  have h : red x.val y.val = (rowR (pos x)).testBit (pos y) := by
    rw [red, ite_eq_right hx, ite_eq_right hy, bne_iff_ne.2 fun h ↦ hxy (Fin.ext h)]
    exact Bool.true_and _
  rw [graph_adj, h]

/-- A core vertex that copies a sigma vertex has its colours towards the rest of the graph. -/
theorem adj_copy (hx : ¬x.val < 1566) (hy : y.val < 1566) (ht : vt (pos x) < 30) :
    graph.Adj x y ↔ mathon.Adj (sigV (vt (pos x))) (toMV y) := by
  have h : red x.val y.val = mathonB (sigNum (vt (pos x))) (skip y.val) := by
    rw [red, ite_eq_right hx, ite_eq_left hy, typeB]
    exact ite_eq_left ht
  rw [graph_adj, h]
  exact mathonB_iff (sigNum_lt _ ht) (skip_lt hy)

/-- A constant core vertex has one colour towards the rest of the graph. -/
theorem adj_const (hx : ¬x.val < 1566) (hy : y.val < 1566) (c : Bool)
    (ht : vt (pos x) = constCode c) : graph.Adj x y ↔ c = true := by
  have h : red x.val y.val = typeB (constCode c) (skip y.val) := by
    rw [red, ite_eq_right hx, ite_eq_left hy]
    exact congrArg (typeB · _) ht
  rw [graph_adj, h]
  cases c
  · exact iff_of_false Bool.false_ne_true Bool.false_ne_true
  · exact iff_of_true rfl rfl

/-- The table `sigR` in terms of `M(797)`. -/
theorem sigR_adj {p q : ℕ} (hp : p < 30) (hq : q < 30) :
    (sigR p).testBit q = true ↔ mathon.Adj (sigV p) (sigV q) := by
  rw [sigR_spec p hp q hq]
  exact mathonB_iff (sigNum_lt p hp) (sigNum_lt q hq)

end R1213
end RamseyIncrement
