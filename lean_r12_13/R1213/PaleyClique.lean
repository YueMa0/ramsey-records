/-
R(12,13) ≥ 1707: `ω(P₇₉₇) ≤ 9`.
-/
module

public import RamseyIncrement.R1212.Paley
public import R1213.Search
public import R1213.PaleyTables

@[expose] public section

/-!
# `P₇₉₇` has no `K₁₀`

`x ↦ (x - u) / (v - u)` preserves adjacency when `v - u` is a nonzero square, and sends `u, v` to
`0, 1`.  So a `K₁₀` through `u, v` would give a `K₈` in the common neighbourhood of `0` and `1`,
which has 198 vertices and is searched here.

The theorem and this reduction are those of `RamseyIncrement/R1212/PaleyClique.lean` in the
repository r1212-1642.  The search is a different one, which needs less time and memory.
-/

namespace RamseyIncrement
namespace R1213

open R1212 Search

/-! ## The tables -/

/-- Neighbours, by code. -/
def hoodRow : ℕ → ℕ := entry 250 hoodRowT

/-- Vertices that are not neighbours, by code. -/
def hoodNon : ℕ → ℕ := entry 250 hoodNonT

/-- Single vertices, by code. -/
def hoodBit : ℕ → ℕ := entry 250 hoodBitT

/-- All 198 vertices. -/
def hoodFull : ℕ := 2 ^ 250 - 1

/-- `d` is a nonzero square mod 797, by Euler's criterion. -/
def isSq (d : ℕ) : Bool := d != 0 && d ^ 398 % 797 == 1

/-- Adjacency of the vertices with positions `i` and `j`. -/
def hoodAdj (i j : ℕ) : Bool := i != j && isSq ((hoodV i + 797 - hoodV j) % 797)

-- check the lemmas one at a time: each `decide +kernel` holds a kernel cache
set_option Elab.async false

theorem hoodV_lt : ∀ i < 198, hoodV i < 797 := by decide +kernel

/-- Every common neighbour of `0` and `1` is listed. -/
theorem hoodPos_spec : ∀ w < 797, isSq w = true → isSq ((w + 796) % 797) = true →
    hoodPos w < 198 ∧ hoodV (hoodPos w) = w := by decide +kernel

/-- Rows `a, …, a + 32` of the table of neighbours. -/
abbrev HoodRows (a : ℕ) : Prop :=
  ∀ i < 33, ∀ j < 198, mem (hoodRow (code 211 (a + i))) j = hoodAdj (a + i) j

theorem hood_rows_1 : HoodRows 0 := by decide +kernel

theorem hood_rows_2 : HoodRows 33 := by decide +kernel

theorem hood_rows_3 : HoodRows 66 := by decide +kernel

theorem hood_rows_4 : HoodRows 99 := by decide +kernel

theorem hood_rows_5 : HoodRows 132 := by decide +kernel

theorem hood_rows_6 : HoodRows 165 := by decide +kernel

theorem hoodRow_spec {i j : ℕ} (hi : i < 198) (hj : j < 198) :
    mem (hoodRow (code 211 i)) j = hoodAdj i j := by
  have h : HoodRows (33 * (i / 33)) := by
    have : i / 33 < 6 := by omega
    interval_cases i / 33
    exacts [hood_rows_1, hood_rows_2, hood_rows_3, hood_rows_4, hood_rows_5, hood_rows_6]
  have := h (i % 33) (Nat.mod_lt _ (by norm_num)) j hj
  rwa [Nat.div_add_mod] at this

theorem hoodNon_row : ∀ i < 198, hoodNon (code 211 i) >>> 52 =
    (hoodRow (code 211 i) >>> 52) ^^^ (2 ^ 198 - 1) ^^^ 2 ^ i := by decide +kernel

theorem hoodBit_row : ∀ i < 198, hoodBit (code 211 i) >>> 52 = 2 ^ i := by decide +kernel

theorem mem_shift (X j : ℕ) : mem X j = (X >>> 52).testBit j := by
  rw [mem, Nat.testBit_shiftRight, Nat.add_comm]

theorem hood_good : Good 211 hoodRow hoodNon hoodBit 198 fun i j ↦ hoodAdj i j = true where
  mem_row i hi j hj h := (hoodRow_spec hi hj).trans h
  mem_non i hi j hj h := by
    have hm : (2 ^ 198 - 1).testBit j = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hj
    rw [mem_shift, hoodNon_row i hi, Nat.testBit_xor, Nat.testBit_xor, ← mem_shift,
      hoodRow_spec hi hj, hm, Nat.testBit_two_pow] at h
    by_cases hij : i = j
    · subst hij
      simp [hoodAdj] at h
    · refine ⟨hij, fun h' ↦ ?_⟩
      simp [hij, h'] at h
  mem_bit i hi j _ := by
    rw [mem_shift, hoodBit_row i hi, Nat.testBit_two_pow]
    exact decide_eq_decide.2 eq_comm
  bit_lt r := entry_lt 250 hoodBitT r

theorem mem_hoodFull {i : ℕ} (hi : i < 198) : mem hoodFull i = true := by
  rw [mem, hoodFull, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem hoodFull_lt : hoodFull < 2 ^ (198 + 52) := by decide +kernel

/-! ## The search -/

/-- The part of the search with the least vertex of the clique in `[a, b)`. -/
abbrev HoodPart (a b : ℕ) : Prop :=
  chunk 211 hoodRow hoodNon hoodBit 7 hoodFull hoodFull a b = true

theorem hood_part_1 : HoodPart 0 4 := by decide +kernel

theorem hood_part_2 : HoodPart 4 7 := by decide +kernel

theorem hood_part_3 : HoodPart 7 11 := by decide +kernel

theorem hood_part_4 : HoodPart 11 16 := by decide +kernel

theorem hood_part_5 : HoodPart 16 21 := by decide +kernel

theorem hood_part_6 : HoodPart 21 27 := by decide +kernel

theorem hood_part_7 : HoodPart 27 35 := by decide +kernel

theorem hood_part_8 : HoodPart 35 44 := by decide +kernel

theorem hood_part_9 : HoodPart 44 58 := by decide +kernel

theorem hood_part_10 : HoodPart 58 82 := by decide +kernel

theorem hood_part_11 : HoodPart 82 198 := by decide +kernel

/-- The common neighbourhood of `0` and `1` contains no `K₈`. -/
theorem hood_search {K : Finset ℕ} (hK : Clique 198 (fun i j ↦ hoodAdj i j = true) K) :
    K.card ≤ 7 := by
  have g := hood_good
  have h₁ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_1
    fun K _ _ ⟨i, _, _, hi⟩ ↦ absurd hi (Nat.not_lt_zero i)
  have h₂ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_2 h₁
  have h₃ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_3 h₂
  have h₄ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_4 h₃
  have h₅ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_5 h₄
  have h₆ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_6 h₅
  have h₇ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_7 h₆
  have h₈ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_8 h₇
  have h₉ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_9 h₈
  have h₁₀ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_10 h₉
  have h₁₁ := chunk_sound g hoodFull_lt hoodFull_lt hood_part_11 h₁₀
  rcases K.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · exact h₁₁ K hK (fun j hj ↦ mem_hoodFull (hK.lt j hj))
      ⟨i, hi, mem_hoodFull (hK.lt i hi), hK.lt i hi⟩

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

theorem adj_hoodV {i j : ℕ} (hj : j < 198) (hij : i ≠ j) :
    paley.Adj (hoodV i : F) (hoodV j : F) ↔ hoodAdj i j = true := by
  rw [paley_adj, ← isSq_sub (hoodV_lt j hj), hoodAdj, bne_iff_ne.2 hij, Bool.true_and]

theorem mem_hood {w : F} (h0 : paley.Adj w 0) (h1 : paley.Adj w 1) :
    hoodPos w.val < 198 ∧ ((hoodV (hoodPos w.val) : ℕ) : F) = w := by
  have hw := ZMod.val_lt w
  have hw0 : isSq w.val = true := by
    rw [isSq_iff hw, ZMod.natCast_zmod_val]
    simpa [paley_adj] using h0
  have hw1 : isSq ((w.val + 796) % 797) = true := by
    have := (isSq_sub (x := w.val) (y := 1) (by norm_num)).2
    rw [ZMod.natCast_zmod_val, Nat.cast_one] at this
    exact this h1
  obtain ⟨hlt, heq⟩ := hoodPos_spec w.val hw hw0 hw1
  exact ⟨hlt, by rw [heq, ZMod.natCast_zmod_val]⟩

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
  have hH : ∀ x ∈ K', hoodPos (f x).val < 198 ∧ ((hoodV (hoodPos (f x).val) : ℕ) : F) = f x := by
    intro x hx
    obtain ⟨hxK, hxu, hxv⟩ := hK'mem x hx
    apply mem_hood
    · rw [← hfu]; exact hfadj x hxK u hu hxu
    · rw [← hfv]; exact hfadj x hxK v hv hxv
  let g : F → ℕ := fun x ↦ hoodPos (f x).val
  have hginj : Set.InjOn g K' := by
    intro x hx y hy hxy
    have h1 := (hH x hx).2
    have h2 := (hH y hy).2
    simp only [g] at hxy
    rw [hxy] at h1
    have hfxy : f x = f y := h1.symm.trans h2
    simp only [f] at hfxy
    have := mul_right_cancel₀ (inv_ne_zero hd0) hfxy
    exact sub_left_injective this
  have hTcard : (K'.image g).card = 8 := by rw [Finset.card_image_of_injOn hginj, hK'card]
  have hTclique : Clique 198 (fun i j ↦ hoodAdj i j = true) (K'.image g) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      exact (hH x hx).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      have hxy : x ≠ y := fun h ↦ hij (by rw [h])
      rw [← adj_hoodV (hH y hy).1 hij, (hH x hx).2, (hH y hy).2]
      exact hfadj x (hK'mem x hx).1 y (hK'mem y hy).1 hxy
  have := hood_search hTclique
  omega

end R1213
end RamseyIncrement
