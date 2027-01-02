/-
The Mathon graph `M(797)` on the numbers `0, …, 1595`.
-/
module

public import RamseyIncrement.R1212.Mathon
public import RamseyBlocks.Paley

@[expose] public section

/-!
# `M(797)` as a program on numbers

`mathonB k l` is the colour of the pair `k, l` of vertices of `M(797)`; `true` is red (adjacent).
`M(797)` has no clique of 11 vertices in either colour (`mathon_clique`).
-/

namespace RamseyBlocks

open RamseyIncrement RamseyIncrement.R1212 RamseyIncrement.R1212.MV SimpleGraph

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

/-! ## Both colours -/

/-- `G` for red (`true`), `Gᶜ` for blue (`false`). -/
def colG {V : Type*} : Bool → SimpleGraph V → SimpleGraph V
  | true, G => G
  | false, G => Gᶜ

theorem colG_adj {V : Type*} (c : Bool) (G : SimpleGraph V) (x y : V) :
    (colG c G).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ c = true) := by
  cases c
  · show Gᶜ.Adj x y ↔ _
    rw [compl_adj]
    simp
  · show G.Adj x y ↔ _
    exact ⟨fun h ↦ ⟨G.ne_of_adj h, iff_of_true h rfl⟩, fun h ↦ h.2.2 rfl⟩

theorem mathon_colG_cliqueFree (c : Bool) : (colG c mathon).CliqueFree 11 := by
  have h := mathon_isRamseyFree paley_cliqueFree
  cases c
  · exact h.2
  · exact h.1

/-- Vertices of `M(797)`, given by their numbers, are joined in colour `c`. -/
def mAdj (c : Bool) (k l : ℕ) : Prop := k ≠ l ∧ mathonB k l = c

theorem mAdj_symm {c : Bool} {k l : ℕ} (hk : k < 1596) (hl : l < 1596) (h : mAdj c k l) :
    mAdj c l k := ⟨h.1.symm, (mathonB_symm hl hk).trans h.2⟩

/-- **A clique of `M(797)` has at most `10` vertices, in both colours.** -/
theorem mathon_clique (c : Bool) {L : Finset ℕ} (hL : Search.Clique 1596 (mAdj c) L) :
    L.card ≤ 10 := by
  classical
  by_contra hcard
  have hinj : Set.InjOn mvOf (L : Set ℕ) := fun x hx y hy h ↦
    mvOf_inj (hL.lt x (Finset.mem_coe.1 hx)) (hL.lt y (Finset.mem_coe.1 hy)) h
  have hclique : (colG c mathon).IsClique ((L.image mvOf : Finset MV) : Set MV) := by
    intro u hu v hv huv
    rw [Finset.coe_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy := hL.adj x hx y hy fun h ↦ huv (by rw [h])
    rw [colG_adj]
    refine ⟨huv, ?_⟩
    rw [← mathonB_iff (hL.lt x hx) (hL.lt y hy), hxy.2]
  have hcard' : 11 ≤ (L.image mvOf).card := by
    rw [Finset.card_image_of_injOn hinj]
    omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hcard'
  exact mathon_colG_cliqueFree c t ⟨hclique.subset (Finset.coe_subset.2 hts), htc⟩

end RamseyBlocks
