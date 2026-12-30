/-
R(12,13) ≥ 1707: covering all items of a clique by one or two vertices.
-/
module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Few disjoint items are covered by few vertices

`item` is a symmetric relation on numbers; it may hold for a single vertex (`item u u`).  We look
for a small set of vertices of `K` that meets every item in `K`, so that deleting it leaves no item.

* `cover_one`: if `K` contains no two disjoint items and no triangle of items, one vertex is enough;
* `cover_two`: if `K` contains no three pairwise disjoint items, no triangle and no pentagon of
  items, two vertices are enough.

(A graph without three disjoint edges, triangles and pentagons is covered by two vertices.)
-/

namespace RamseyIncrement
namespace R1213

/-- `K` contains `k` pairwise disjoint items. -/
def Has (item : ℕ → ℕ → Prop) : ℕ → Finset ℕ → Prop
  | 0, _ => True
  | k + 1, K => ∃ u ∈ K, ∃ v ∈ K, item u v ∧ Has item k ((K.erase u).erase v)

variable {item : ℕ → ℕ → Prop} {K : Finset ℕ}

theorem has_two {u v w x : ℕ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hx : x ∈ K)
    (huv : item u v) (hwx : item w x) (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    Has item 2 K :=
  ⟨u, hu, v, hv, huv, w, by simp [hw, hwu, hwv], x, by simp [hx, hxu, hxv], hwx, trivial⟩

theorem has_three {u v w x y z : ℕ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hx : x ∈ K)
    (hy : y ∈ K) (hz : z ∈ K) (huv : item u v) (hwx : item w x) (hyz : item y z)
    (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hyw : y ≠ w) (hyx : y ≠ x) (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) (hzx : z ≠ x) :
    Has item 3 K :=
  ⟨u, hu, v, hv, huv, w, by simp [hw, hwu, hwv], x, by simp [hx, hxu, hxv], hwx,
    y, by simp [hy, hyu, hyv, hyw, hyx], z, by simp [hz, hzu, hzv, hzw, hzx], hyz, trivial⟩

/-- No triangle of items in `K`. -/
def NoTriangle (item : ℕ → ℕ → Prop) (K : Finset ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, u ≠ v → v ≠ w → u ≠ w → item u v → item v w → item u w → False

/-- No pentagon `u v w x y` of items in `K`. -/
def NoPentagon (item : ℕ → ℕ → Prop) (K : Finset ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, ∀ x ∈ K, ∀ y ∈ K, [u, v, w, x, y].Nodup →
    item u v → item v w → item w x → item x y → item y u → False

/-- Two vertices that meet every item. -/
theorem cover_of_pair {a b : ℕ}
    (h : ∀ i ∈ K, ∀ j ∈ K, item i j → i = a ∨ i = b ∨ j = a ∨ j = b) :
    ∃ S ⊆ K, K.card ≤ S.card + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j := by
  refine ⟨(K.erase a).erase b, (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
  · have h1 := Finset.pred_card_le_card_erase (s := K) (a := a)
    have h2 := Finset.pred_card_le_card_erase (s := K.erase a) (a := b)
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_erase] at hi hj
    rcases h i hi.2.2 j hj.2.2 hij with e | e | e | e
    · exact hi.2.1 e
    · exact hi.1 e
    · exact hj.2.1 e
    · exact hj.1 e

/-- Without two disjoint items and without triangles, one vertex meets every item. -/
theorem cover_one (symm : ∀ i j, item i j → item j i) (h2 : ¬Has item 2 K)
    (tri : NoTriangle item K) :
    ∃ S ⊆ K, K.card ≤ S.card + 1 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j := by
  have cover : ∀ a, (∀ i ∈ K, ∀ j ∈ K, item i j → i = a ∨ j = a) →
      ∃ S ⊆ K, K.card ≤ S.card + 1 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j := fun a h ↦ by
    refine ⟨K.erase a, Finset.erase_subset _ _, ?_, fun i hi j hj hij ↦ ?_⟩
    · have := Finset.pred_card_le_card_erase (s := K) (a := a)
      omega
    · rw [Finset.mem_erase] at hi hj
      rcases h i hi.2 j hj.2 hij with e | e
      · exact hi.1 e
      · exact hj.1 e
  by_cases hex : ∃ u ∈ K, ∃ v ∈ K, item u v
  swap
  · exact cover 0 fun i hi j hj hij ↦ (hex ⟨i, hi, j, hj, hij⟩).elim
  obtain ⟨u, hu, v, hv, huv⟩ := hex
  -- every item meets `u` or `v`
  have meet : ∀ i ∈ K, ∀ j ∈ K, item i j → i = u ∨ i = v ∨ j = u ∨ j = v := fun i hi j hj hij ↦ by
    by_contra h
    push Not at h
    exact h2 (has_two hu hv hi hj huv hij h.1 h.2.1 h.2.2.1 h.2.2.2)
  by_cases hall : ∀ i ∈ K, ∀ j ∈ K, item i j → i = u ∨ j = u
  · exact cover u hall
  -- an item `v w` that does not contain `u`
  obtain ⟨w, hw, hwu, hvw⟩ : ∃ w ∈ K, w ≠ u ∧ item v w := by
    push Not at hall
    obtain ⟨i, hi, j, hj, hij, hiu, hju⟩ := hall
    rcases meet i hi j hj hij with e | e | e | e
    · exact (hiu e).elim
    · exact ⟨j, hj, hju, e ▸ hij⟩
    · exact (hju e).elim
    · exact ⟨i, hi, hiu, symm _ _ (e ▸ hij)⟩
  refine cover v fun i hi j hj hij ↦ ?_
  by_contra h
  push Not at h
  -- an item `u x` that does not contain `v`
  obtain ⟨x, hx, hxv, hux⟩ : ∃ x ∈ K, x ≠ v ∧ item u x := by
    rcases meet i hi j hj hij with e | e | e | e
    · exact ⟨j, hj, h.2, e ▸ hij⟩
    · exact (h.1 e).elim
    · exact ⟨i, hi, h.1, symm _ _ (e ▸ hij)⟩
    · exact (h.2 e).elim
  by_cases huv' : u = v
  · subst huv'
    exact h2 (has_two hu hu hi hj huv hij h.1 h.1 h.2 h.2)
  by_cases hwx : w = x
  · subst hwx
    exact tri u hu v hv w hw huv' hxv.symm hwu.symm huv hvw hux
  · exact h2 (has_two hv hw hu hx hvw hux huv' hwu.symm hxv (Ne.symm hwx))

/-- The case of two disjoint items `u v` and `w x`, where all items not contained in
`{u, v, w, x}` pass through `u` or `w`. -/
theorem cover_square (symm : ∀ i j, item i j → item j i) (h3 : ¬Has item 3 K)
    (tri : NoTriangle item K) (pent : NoPentagon item K) (loop : ∀ i ∈ K, ¬item i i)
    {u v w x : ℕ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hx : x ∈ K)
    (huv : item u v) (hwx : item w x) (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u) (hxv : x ≠ v)
    (out : ∀ i ∈ K, ∀ j ∈ K, item i j → (i = u ∨ i = v ∨ i = w ∨ i = x) ∨
      (j = u ∨ j = v ∨ j = w ∨ j = x))
    (nv : ∀ y ∈ K, item v y → y = u ∨ y = w ∨ y = x)
    (nx : ∀ y ∈ K, item x y → y = u ∨ y = v ∨ y = w) :
    ∃ S ⊆ K, K.card ≤ S.card + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j := by
  have huv' : u ≠ v := fun e ↦ loop u hu (e ▸ huv)
  have hwx' : w ≠ x := fun e ↦ loop w hw (e ▸ hwx)
  by_cases hvx : item v x
  · by_cases hz : ∃ z ∈ K, item w z ∧ z ≠ u ∧ z ≠ v ∧ z ≠ x
    · -- the vertices `v`, `w`
      obtain ⟨z, hz, hwz, hzu, hzv, hzx⟩ := hz
      have hzw : z ≠ w := fun e ↦ loop w hw (e ▸ hwz)
      have hux : ¬item u x := fun h ↦ tri u hu v hv x hx huv' hxv.symm hxu.symm huv hvx h
      have hout : ∀ y ∈ K, item u y → y = v ∨ y = w := fun y hy huy ↦ by
        by_contra h
        push Not at h
        have hyu : y ≠ u := fun e ↦ loop u hu (e ▸ huy)
        have hyx : y ≠ x := fun e ↦ hux (e ▸ huy)
        by_cases hyz : y = z
        · subst hyz
          exact pent u hu y hy w hw x hx v hv
            (by simp [hyu.symm, hwu.symm, hxu.symm, huv', h.1, h.2, hyx, hwx', hwv, hxv])
            huy (symm _ _ hwz) hwx (symm _ _ hvx) (symm _ _ huv)
        · exact h3 (has_three hu hy hw hz hv hx huy hwz hvx hwu (Ne.symm h.2) hzu (Ne.symm hyz)
            huv'.symm (Ne.symm h.1) (Ne.symm hwv) (Ne.symm hzv) hxu (Ne.symm hyx) (Ne.symm hwx')
            (Ne.symm hzx))
      refine cover_of_pair (a := v) (b := w) fun i hi j hj hij ↦ ?_
      rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e)
      · subst e
        rcases hout j hj hij with e | e <;> simp [e]
      · simp [e]
      · simp [e]
      · subst e
        rcases nx j hj hij with e | e | e
        · subst e
          exact (hux (symm _ _ hij)).elim
        · simp [e]
        · simp [e]
      · subst e
        rcases hout i hi (symm _ _ hij) with e | e <;> simp [e]
      · simp [e]
      · simp [e]
      · subst e
        rcases nx i hi (symm _ _ hij) with e | e | e
        · subst e
          exact (hux hij).elim
        · simp [e]
        · simp [e]
    · -- the vertices `u`, `x`
      push Not at hz
      have hvw : ¬item v w := fun h ↦ tri v hv w hw x hx (Ne.symm hwv) hwx' hxv.symm h hwx hvx
      have hv' : ∀ y ∈ K, item v y → y = u ∨ y = x := fun y hy h ↦ by
        rcases nv y hy h with e | e | e
        · exact Or.inl e
        · exact (hvw (e ▸ h)).elim
        · exact Or.inr e
      have hw' : ∀ y ∈ K, item w y → y = u ∨ y = x := fun y hy h ↦ by
        by_contra h'
        push Not at h'
        by_cases e : y = v
        · exact hvw (symm _ _ (e ▸ h))
        · exact h'.2 (hz y hy h h'.1 e)
      refine cover_of_pair (a := u) (b := x) fun i hi j hj hij ↦ ?_
      rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e)
      · simp [e]
      · subst e
        rcases hv' j hj hij with e | e <;> simp [e]
      · subst e
        rcases hw' j hj hij with e | e <;> simp [e]
      · simp [e]
      · simp [e]
      · subst e
        rcases hv' i hi (symm _ _ hij) with e | e <;> simp [e]
      · subst e
        rcases hw' i hi (symm _ _ hij) with e | e <;> simp [e]
      · simp [e]
  · -- the vertices `u`, `w`
    have hv' : ∀ y ∈ K, item v y → y = u ∨ y = w := fun y hy h ↦ by
      rcases nv y hy h with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (hvx (e ▸ h)).elim
    have hx' : ∀ y ∈ K, item x y → y = u ∨ y = w := fun y hy h ↦ by
      rcases nx y hy h with e | e | e
      · exact Or.inl e
      · exact (hvx (symm _ _ (e ▸ h))).elim
      · exact Or.inr e
    refine cover_of_pair (a := u) (b := w) fun i hi j hj hij ↦ ?_
    rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e)
    · simp [e]
    · subst e
      rcases hv' j hj hij with e | e <;> simp [e]
    · simp [e]
    · subst e
      rcases hx' j hj hij with e | e <;> simp [e]
    · simp [e]
    · subst e
      rcases hv' i hi (symm _ _ hij) with e | e <;> simp [e]
    · simp [e]
    · subst e
      rcases hx' i hi (symm _ _ hij) with e | e <;> simp [e]

/-- Without three disjoint items, triangles and pentagons, two vertices meet every item. -/
theorem cover_two (symm : ∀ i j, item i j → item j i) (h3 : ¬Has item 3 K)
    (tri : NoTriangle item K) (pent : NoPentagon item K) :
    ∃ S ⊆ K, K.card ≤ S.card + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j := by
  by_cases hloop : ∃ f ∈ K, item f f
  · -- delete such an `f`; the rest has no two disjoint items
    obtain ⟨f, hf, hff⟩ := hloop
    obtain ⟨S, hS, hcard, hfree⟩ := cover_one (K := K.erase f) symm
      (fun h ↦ h3 ⟨f, hf, f, hf, hff, by rwa [Finset.erase_eq_of_notMem (by simp)]⟩)
      (fun u hu v hv w hw ↦ tri u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) w
        (Finset.mem_of_mem_erase hw))
    refine ⟨S, hS.trans (Finset.erase_subset _ _), ?_, hfree⟩
    rw [Finset.card_erase_of_mem hf] at hcard
    omega
  push Not at hloop
  by_cases hex : ∃ u ∈ K, ∃ v ∈ K, item u v
  swap
  · push Not at hex
    exact ⟨K, subset_rfl, by omega, hex⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hex
  by_cases hex' : ∃ w ∈ K, ∃ x ∈ K, item w x ∧ w ≠ u ∧ w ≠ v ∧ x ≠ u ∧ x ≠ v
  swap
  · refine cover_of_pair (a := u) (b := v) fun i hi j hj hij ↦ ?_
    by_contra h
    push Not at h
    exact hex' ⟨i, hi, j, hj, hij, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨w, hw, x, hx, hwx, hwu, hwv, hxu, hxv⟩ := hex'
  have huv' : u ≠ v := fun e ↦ hloop u hu (e ▸ huv)
  have hwx' : w ≠ x := fun e ↦ hloop w hw (e ▸ hwx)
  have out : ∀ i ∈ K, ∀ j ∈ K, item i j → (i = u ∨ i = v ∨ i = w ∨ i = x) ∨
      (j = u ∨ j = v ∨ j = w ∨ j = x) := fun i hi j hj hij ↦ by
    by_contra h
    push Not at h
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := h
    exact h3 (has_three hu hv hw hx hi hj huv hwx hij hwu hwv hxu hxv a1 a2 a3 a4 b1 b2 b3 b4)
  -- one of `u`, `v` has no item with a vertex outside, and so has one of `w`, `x`
  have side : ∀ {a b c d : ℕ}, a ∈ K → b ∈ K → c ∈ K → d ∈ K → item a b → item c d → a ≠ b →
      c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      (∀ y ∈ K, item b y → y = a ∨ y = c ∨ y = d) ∨
        (∀ y ∈ K, item a y → y = b ∨ y = c ∨ y = d) := by
    intro a b c d ha hb hc hd hab hcd hne hca hcb hda hdb
    by_contra h
    push Not at h
    obtain ⟨⟨y, hy, hby, y1, y2, y3⟩, z, hz, haz, z1, z2, z3⟩ := h
    have hyb : y ≠ b := fun e ↦ hloop b hb (e ▸ hby)
    have hza : z ≠ a := fun e ↦ hloop a ha (e ▸ haz)
    by_cases hyz : y = z
    · subst hyz
      exact tri a ha b hb y hy hne (Ne.symm hyb) (Ne.symm y1) hab hby haz
    · exact h3 (has_three hb hy ha hz hc hd hby haz hcd hne (Ne.symm y1) z1 (Ne.symm hyz)
        hcb (Ne.symm y2) hca (Ne.symm z2) hdb (Ne.symm y3) hda (Ne.symm z3))
  have h1 := side hu hv hw hx huv hwx huv' hwu hwv hxu hxv
  have h2 := side hw hx hu hv hwx huv hwx' (Ne.symm hwu) (Ne.symm hxu) (Ne.symm hwv) (Ne.symm hxv)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact cover_square symm h3 tri pent hloop hu hv hw hx huv hwx hwu hwv hxu hxv out h1
      fun y hy h ↦ by rcases h2 y hy h with e | e | e <;> simp [e]
  · exact cover_square symm h3 tri pent hloop hu hv hx hw huv (symm _ _ hwx) hxu hxv hwu hwv
      (fun i hi j hj hij ↦ by
        rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e) <;> simp [e])
      (fun y hy h ↦ by rcases h1 y hy h with e | e | e <;> simp [e])
      fun y hy h ↦ by rcases h2 y hy h with e | e | e <;> simp [e]
  · exact cover_square symm h3 tri pent hloop hv hu hw hx (symm _ _ huv) hwx hwv hwu hxv hxu
      (fun i hi j hj hij ↦ by
        rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e) <;> simp [e])
      (fun y hy h ↦ by rcases h1 y hy h with e | e | e <;> simp [e])
      fun y hy h ↦ by rcases h2 y hy h with e | e | e <;> simp [e]
  · exact cover_square symm h3 tri pent hloop hv hu hx hw (symm _ _ huv) (symm _ _ hwx) hxv hxu
      hwv hwu
      (fun i hi j hj hij ↦ by
        rcases out i hi j hj hij with (e | e | e | e) | (e | e | e | e) <;> simp [e])
      (fun y hy h ↦ by rcases h1 y hy h with e | e | e <;> simp [e])
      fun y hy h ↦ by rcases h2 y hy h with e | e | e <;> simp [e]

end R1213
end RamseyIncrement
