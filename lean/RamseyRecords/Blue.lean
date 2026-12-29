import RamseyRecords.Expand
namespace RamseyRecords
open Finset

variable {i j : Kind} {X Y : Finset Pos} {U W : Finset Slot}

def opposite (i : Kind) (X : Finset Pos) (j : Kind) (p : Pos) :=
  (∀ x ∈ X, step i j x p = false) ∨ (∀ x ∈ X, step j i p x = false)

def Fits (i : Kind) (X : Finset Pos) (U : Finset Slot) :=
  U.card = X.card ∧ (∀ x, X = {x} → U = {mark i x}) ∧
  ∀ j, allowed i j = true → ∀ p, valid j p = true → opposite i X j p → mark j p ∉ U

theorem blue_card (q : Clique (within i) false X) (ok : ∀ a ∈ X, valid i a = true) :
    X.card ≤ 3 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card.mp big
  exact no_blue4 i a b c d (ok _ ha) (ok _ hb) (ok _ hc) (ok _ hd) ab ac ad bc bd cd
    (q a ha b hb ab) (q a ha c hc ac) (q a ha d hd ad) (q b hb c hc bc)
    (q b hb d hd bd) (q c hc d hd cd)

theorem assign (q : Clique (within i) false X) (ok : ∀ a ∈ X, valid i a = true) :
    ∃ U, Fits i X U := by
  have sz := blue_card q ok
  by_cases two : X.card = 2
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < X.card by omega)
    refine ⟨univ.erase (miss i a b),?_,?_,?_⟩
    · simp [card_erase_of_mem,two,Slot]
    · intro x e
      simp [e] at two
    · intro j good p v e
      have h : hits i a b j p = true := by
        rcases e with h|h <;> simp [hits,h a ha,h b hb]
      have eq := doubleB i j good a b (ok _ ha) (ok _ hb) ab (q _ ha _ hb ab) p v h
      simp [eq]
  by_cases one : X.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    refine ⟨{mark i x},by simp,by simp,?_⟩
    intro j good p v h
    apply mt mem_singleton.mp
    have a := mem_singleton_self x
    rcases h with l|r
    · exact (singleB i j good x p (ok x a) v (l _ a)).symm
    · exact singleB j i (allow_rev _ _ good) p x v (ok x a) (r _ a)
  by_cases three : X.card = 3
  · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < X.card by omega)
    refine ⟨univ,by simp [Slot,three],?_,?_⟩
    · intro x eq
      simp [eq] at three
    · intro j good p v h
      exfalso
      apply tripleB i j good a b c (ok _ ha) (ok _ hb) (ok _ hc) ab ac bc
        (q _ ha _ hb ab) (q _ ha _ hc ac) (q _ hb _ hc bc) p v
      rcases h with h|h <;> simp [hits3,h a ha,h b hb,h c hc]
  have eq : X = ∅ := card_eq_zero.mp (by omega)
  exact ⟨∅,by simp [Fits,eq]⟩

theorem separate (qx : Clique (within i) false X) (qy : Clique (within j) false Y)
    (xok : ∀ a ∈ X, valid i a = true) (yok : ∀ b ∈ Y, valid j b = true)
    (u : Fits i X U) (w : Fits j Y W) (good : allowed i j = true)
    (tab : ∀ a ∈ X, ∀ b ∈ Y, step i j a b = false) : Disjoint U W := by
  apply disjoint_left.mpr
  intro z hu hw
  have px : 0 < X.card := u.1 ▸ card_pos.mpr ⟨z,hu⟩
  have py : 0 < Y.card := w.1 ▸ card_pos.mpr ⟨z,hw⟩
  by_cases one : X.card = 1
  · obtain ⟨a,eq⟩ := card_eq_one.mp one
    have ha : a ∈ X := by simp [eq]
    rw [u.2.1 a eq] at hu
    rw [mem_singleton.mp hu] at hw
    exact w.2.2 i (allow_rev _ _ good) a (xok _ ha) (.inr (tab a ha)) hw
  by_cases few : Y.card = 1
  · obtain ⟨a,eq⟩ := card_eq_one.mp few
    have ha : a ∈ Y := by simp [eq]
    rw [w.2.1 a eq] at hw
    rw [mem_singleton.mp hw] at hu
    exact u.2.2 j good a (yok _ ha) (.inl (fun b hb => tab b hb a ha)) hu
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < Y.card by omega)
  exact rectB i j good a b (xok _ ha) (xok _ hb) ab (qx _ ha _ hb ab)
    c d (yok _ hc) (yok _ hd) cd (qy _ hc _ hd cd)
    (tab a ha c hc) (tab a ha d hd) (tab b hb c hc) (tab b hb d hd)

variable {V : Type} [LinearOrder V] {H : Paint V} {f : V → Kind}
  {Q : Finset (V × Pos)}

theorem split (sym : Symmetric H) (q : Clique (expand H f) false Q)
    (s : safe f Q) (good : Suitable H f) :
    ∃ L : Slot → Finset V, (∀ t, L t ⊆ Bl Q) ∧
    (∀ t, Clique H false (L t)) ∧ Q.card = (L 0).card + (L 1).card + (L 2).card := by
  let g (x : V) := Classical.choose (assign (inside q x) (safe_in s x))
  have fits (x : V) : Fits (f x) (B Q x) (g x) :=
    Classical.choose_spec (assign (inside q x) (safe_in s x))
  let L (a : Slot) := (Bl Q).filter fun x => a ∈ g x
  refine ⟨L,fun a => filter_subset _ _,?_,?_⟩
  · have wrong {x y : V} (lt : x < y) (e : H x y = true) : Disjoint (g x) (g y) :=
      separate (inside q x) (inside q y) (safe_in s x) (safe_in s y)
        (fits x) (fits y) (good _ _ lt.ne e) (between q lt e)
    intro a x hx y hy ne
    have ax := (mem_filter.mp hx).2
    have ay := (mem_filter.mp hy).2
    apply Bool.eq_false_iff.mpr
    intro red
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact disjoint_left.mp (wrong lt red) ax ay
    · exact disjoint_left.mp (wrong gt ((sym _ _).trans red)) ay ax
  · have eq (x : V) : (B Q x).card = ∑ a : Slot, if a ∈ g x then 1 else 0 := by
      rw [← (fits x).1]
      have h : g x = (univ : Finset Slot).filter (fun a => a ∈ g x) := by ext; simp
      exact (congrArg Finset.card h).trans (card_filter _ _)
    rw [← count_bunch Q]
    change ∑ x ∈ Bl Q, (B Q x).card = _
    simp_rw [eq]
    rw [sum_comm]
    have sums (a : Slot) : (∑ x ∈ Bl Q, if a ∈ g x then 1 else 0) = (L a).card :=
      (card_filter _ _).symm
    simp_rw [sums]
    exact Fin.sum_univ_three _

end RamseyRecords
