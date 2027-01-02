/-
`ω(P₇₉₇) ≤ 9`.
-/
module

public import RamseyIncrement.R1212.Paley
public import RamseyBlocks.PaleySearch

@[expose] public section

/-!
# `P₇₉₇` has no `K₁₀`

`x ↦ (x - u) / (v - u)` preserves adjacency when `v - u` is a nonzero square, and sends `u, v` to
`0, 1`.  So a `K₁₀` through `u, v` would give a `K₈` in the common neighbourhood of `0` and `1`,
which has 198 vertices and is searched in `PaleySearch.lean`.

The theorem and this reduction are those of `RamseyIncrement/R1212/PaleyClique.lean` in the
repository r1212-1642.  The search is a different one, which needs less time and memory.
-/

namespace RamseyBlocks

open RamseyIncrement RamseyIncrement.R1212 Search

/-! ## The reduction -/

theorem isSq_iff {d : ℕ} (hd : d < 797) : isSq d = true ↔ QR (d : F) := by
  rw [QR_iff_pow, ZMod.val_natCast_of_lt hd]
  simp [isSq]

theorem natCast_sub_eq {x y : ℕ} (hy : y < 797) :
    ((x : F) - (y : F)) = (((x + 797 - y) % 797 : ℕ) : F) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-- `isSq` decides adjacency in the Paley graph. -/
theorem isSq_sub {x y : ℕ} (hy : y < 797) :
    isSq ((x + 797 - y) % 797) = true ↔ QR ((x : F) - (y : F)) := by
  rw [isSq_iff (Nat.mod_lt _ (by norm_num)), natCast_sub_eq hy]

theorem paleyB_iff {x y : ℕ} (hx : x < 797) (hy : y < 797) :
    paleyB x y = true ↔ paley.Adj (x : F) (y : F) := by
  rw [paley_adj, ← isSq_sub hy, paleyB, Bool.and_eq_true, bne_iff_ne, and_iff_right_iff_imp]
  rintro h rfl
  rw [isSq_iff (Nat.mod_lt _ (by norm_num)), ← natCast_sub_eq hx, sub_self] at h
  exact h.1 rfl

theorem paleyB_symm {x y : ℕ} (hx : x < 797) (hy : y < 797) : paleyB x y = paleyB y x :=
  Bool.eq_iff_iff.2 ((paleyB_iff hx hy).trans (paley.adj_comm _ _ |>.trans (paleyB_iff hy hx).symm))

theorem mem_hood {w : F} (h0 : paley.Adj w 0) (h1 : paley.Adj w 1) :
    ∃ i < paleyHood.m, paleyHood.hood i = w.val := by
  have hw := ZMod.val_lt w
  have hw0 : isSq w.val = true := by
    rw [isSq_iff hw, ZMod.natCast_zmod_val]
    simpa [paley_adj] using h0
  have hw1 : isSq ((w.val + 796) % 797) = true := by
    have := (isSq_sub (x := w.val) (y := 1) (by norm_num)).2
    rw [ZMod.natCast_zmod_val, Nat.cast_one] at this
    exact this h1
  exact paleyHood_spec w.val hw hw0 hw1

/-- The common neighbourhood of `0` and `1` contains no `K₈`. -/
theorem hood_card_le {K : Finset F} (hK : ∀ x ∈ K, paley.Adj x 0 ∧ paley.Adj x 1)
    (hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → paley.Adj x y) : K.card ≤ 7 := by
  classical
  have irrefl : ∀ x, paleyB x x = false := fun x ↦ by simp [paleyB]
  have symm : ∀ i < paleyHood.m, ∀ j < paleyHood.m, paleyB (paleyHood.hood i) (paleyHood.hood j) =
      paleyB (paleyHood.hood j) (paleyHood.hood i) := fun i hi j hj ↦
    paleyB_symm (paleyHood_lt i hi) (paleyHood_lt j hj)
  rw [← Finset.card_image_of_injective K (ZMod.val_injective 797)]
  refine paleyHood_ok.card_le irrefl symm (paleyHood_searched (paleyHood_ok.good irrefl symm))
    (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact mem_hood (hK w hw).1 (hK w hw).2
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [paleyB_iff (ZMod.val_lt v) (ZMod.val_lt w), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hadj v hv w hw fun e ↦ hxy (by rw [e])

/-- **`ω(P₇₉₇) ≤ 9`.** -/
theorem paley_cliqueFree : paley.CliqueFree 10 := by
  classical
  intro K hK
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ K, ∃ v ∈ K, u ≠ v := by
    have : 1 < K.card := by rw [hK.card_eq]; norm_num
    exact Finset.one_lt_card.1 this
  have hd : QR (v - u) := hK.isClique hv hu huv.symm
  set d := v - u with hd_def
  have hd0 : d ≠ 0 := hd.1
  let f : F → F := fun x ↦ (x - u) * d⁻¹
  have hfadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → paley.Adj (f x) (f y) := by
    intro x hx y hy hxy
    have hxy' : QR (x - y) := hK.isClique hx hy hxy
    have : f x - f y = (x - y) * d⁻¹ := by simp only [f]; ring
    rw [paley_adj, this]
    exact hxy'.mul hd.inv
  have hfu : f u = 0 := by simp [f]
  have hfv : f v = 1 := by simp only [f]; rw [← hd_def]; exact mul_inv_cancel₀ hd0
  set K' := (K.erase u).erase v with hK'
  have hK'mem : ∀ x ∈ K', x ∈ K ∧ x ≠ u ∧ x ≠ v := by
    intro x hx
    rw [hK', Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  have hK'card : K'.card = 8 := by
    rw [hK', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu, hK.card_eq]
  have hfinj : Set.InjOn f (K' : Set F) := fun x _ y _ hxy ↦
    sub_left_injective (mul_right_cancel₀ (inv_ne_zero hd0) hxy)
  have := hood_card_le (K := K'.image f)
    (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hyK, hyu, hyv⟩ := hK'mem y hy
      constructor
      · rw [← hfu]; exact hfadj y hyK u hu hyu
      · rw [← hfv]; exact hfadj y hyK v hv hyv)
    (fun x hx y hy hxy ↦ by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact hfadj x' (hK'mem x' hx').1 y' (hK'mem y' hy').1 fun h ↦ hxy (by rw [h]))
  rw [Finset.card_image_of_injOn hfinj, hK'card] at this
  omega

end RamseyBlocks
