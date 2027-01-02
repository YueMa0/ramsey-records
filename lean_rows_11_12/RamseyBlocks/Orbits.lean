/-
Graphs with a cyclic group of symmetries that has several orbits, without large cliques.
-/
module

public import RamseyBlocks.Cayley

@[expose] public section

/-!
# The graph `H` of the constant blue vertices, if its symmetries have several orbits

`H` is a graph on `m` copies of the cyclic group of order `n`; the element `x` of copy `i` has the
number `i n + x`.  The colour between the element `x` of copy `i` and the element `y` of copy `j`
depends only on `i`, `j` and `y - x`: it is red if the bit `(i m + j) n + (y - x)` of `conn` is not
set.

A translation moves the least vertex of a red clique to the element `0` of its copy `i`.  The other
vertices are then red neighbours of this element in the copies `i, …, m - 1`.  So it is enough to
search these neighbours for a clique with one vertex less, for each `i` (`redBound`).
-/

namespace RamseyBlocks

open Search

/-- A graph on several copies of a cyclic group. -/
structure Orbits where
  /-- The number of copies. -/
  m : ℕ
  /-- The order of the cyclic group. -/
  n : ℕ
  /-- The sets of the blue differences, `n` bits for each pair of copies. -/
  conn : ℕ

namespace Orbits

variable (H : Orbits)

/-- The number of vertices. -/
def h : ℕ := H.m * H.n

/-- The bit of `conn` for two vertices. -/
def diff (x y : ℕ) : ℕ := (x / H.n * H.m + y / H.n) * H.n + subMod H.n (y % H.n) (x % H.n)

/-- The red edges. -/
def red (x y : ℕ) : Bool :=
  decide (x < H.h) && decide (y < H.h) && (x != y && !H.conn.testBit (H.diff x y))

/-- The translation by `-z`. -/
def shift (z x : ℕ) : ℕ := x / H.n * H.n + subMod H.n (x % H.n) z

/-- What the kernel checks about the graph. -/
structure Checks : Prop where
  n_pos : 0 < H.n
  conn_symm : ∀ i < H.m, ∀ j < H.m, ∀ d < H.n, H.conn.testBit ((i * H.m + j) * H.n + d) =
    H.conn.testBit ((j * H.m + i) * H.n + subMod H.n 0 d)

/-- What the kernel checks about the tables `I` for the red neighbours of the element `0` of copy
`i` in the copies `i, …, m - 1`. -/
structure HoodChecks (i : ℕ) (I : Induced) : Prop extends I.Checks H.red where
  hood_spec : ∀ x < H.h, i * H.n ≤ x → H.red (i * H.n) x = true → ∃ k < I.m, I.hood k = x

/-- For each of the first `i` copies there are tables, and the search has shown that these red
neighbours contain no red clique with more than `t + 1` vertices. -/
inductive Searched (t : ℕ) : ℕ → Prop
  | nil : Searched t 0
  | cons {i : ℕ} {I : Induced} : Searched t i → H.HoodChecks i I → I.RowsDone H.red t 0 I.m →
      Searched t (i + 1)

variable {H}

theorem Searched.exists_hood {t m : ℕ} (S : H.Searched t m) :
    ∀ i < m, ∃ I : Induced, H.HoodChecks i I ∧ I.RowsDone H.red t 0 I.m := by
  induction S with
  | nil => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | cons _ C rows ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact ih i h
    · exact ⟨_, C, rows⟩

theorem red_iff {x y : ℕ} : H.red x y = true ↔
    x < H.h ∧ y < H.h ∧ x ≠ y ∧ H.conn.testBit (H.diff x y) = false := by
  simp [red, and_assoc]

theorem red_irrefl (x : ℕ) : H.red x x = false := by simp [red]

theorem copy_lt {x : ℕ} (hx : x < H.h) : x / H.n < H.m :=
  Nat.div_lt_of_lt_mul (by rwa [h, Nat.mul_comm] at hx)

namespace Checks

variable (C : H.Checks)
include C

theorem mod_lt (x : ℕ) : x % H.n < H.n := Nat.mod_lt _ C.n_pos

theorem shift_div (z x : ℕ) : H.shift z x / H.n = x / H.n := by
  rw [shift, Nat.add_comm, Nat.add_mul_div_right _ _ C.n_pos,
    Nat.div_eq_of_lt (subMod_lt C.n_pos _ _), Nat.zero_add]

theorem shift_mod (z x : ℕ) : H.shift z x % H.n = subMod H.n (x % H.n) z := by
  rw [shift, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (subMod_lt C.n_pos _ _)]

theorem shift_lt (z : ℕ) {x : ℕ} (hx : x < H.h) : H.shift z x < H.h := by
  have h1 : (x / H.n + 1) * H.n ≤ H.m * H.n := Nat.mul_le_mul_right _ (copy_lt hx)
  have h2 := subMod_lt C.n_pos (x % H.n) z
  rw [Nat.add_mul] at h1
  unfold shift h
  omega

theorem shift_inj {x y z : ℕ} (hz : z < H.n) (e : H.shift z x = H.shift z y) : x = y := by
  have h1 : x / H.n = y / H.n := by rw [← C.shift_div z x, ← C.shift_div z y, e]
  have h2 : subMod H.n (x % H.n) z = subMod H.n (y % H.n) z := by
    rw [← C.shift_mod, ← C.shift_mod, e]
  have h3 : x % H.n = y % H.n := by
    have hx := C.mod_lt x
    have hy := C.mod_lt y
    rw [subMod_eq hx hz, subMod_eq hy hz] at h2
    split_ifs at h2 <;> omega
  rw [← Nat.div_add_mod x H.n, ← Nat.div_add_mod y H.n, h1, h3]

theorem diff_shift {z : ℕ} (hz : z < H.n) (x y : ℕ) :
    H.diff (H.shift z x) (H.shift z y) = H.diff x y := by
  rw [diff, C.shift_div, C.shift_div, C.shift_mod, C.shift_mod,
    subMod_subMod (C.mod_lt y) (C.mod_lt x) hz, diff]

theorem red_symm {x y : ℕ} (e : H.red x y = true) : H.red y x = true := by
  rw [red_iff] at e ⊢
  obtain ⟨hx, hy, hne, e⟩ := e
  refine ⟨hy, hx, hne.symm, ?_⟩
  have h1 := subMod_subMod (C.mod_lt x) (C.mod_lt y) (C.mod_lt x)
  rw [subMod_self (C.mod_lt x)] at h1
  rw [diff, ← h1, ← C.conn_symm _ (copy_lt hx) _ (copy_lt hy) _ (subMod_lt C.n_pos _ _)]
  exact e

theorem red_comm (x y : ℕ) : H.red x y = H.red y x :=
  Bool.eq_iff_iff.2 ⟨C.red_symm, C.red_symm⟩

/-- Translations preserve the red edges. -/
theorem red_shift {x y z : ℕ} (hz : z < H.n) (e : H.red x y = true) :
    H.red (H.shift z x) (H.shift z y) = true := by
  rw [red_iff] at e ⊢
  obtain ⟨hx, hy, hne, e⟩ := e
  exact ⟨C.shift_lt z hx, C.shift_lt z hy, fun e' ↦ hne (C.shift_inj hz e'),
    by rw [C.diff_shift hz, e]⟩

/-- **Red cliques of `H` have at most `t + 2` vertices**, if the searches for all copies are
done. -/
theorem redBound {t : ℕ} (S : H.Searched t H.m) : RedBound H.h H.red (t + 2) where
  lt x y e := ⟨(red_iff.1 e).1, (red_iff.1 e).2.1⟩
  symm _ _ e := C.red_symm e
  irrefl := red_irrefl
  bound L hL hred := by
    classical
    rcases L.eq_empty_or_nonempty with rfl | hne
    · simp
    -- the least vertex `z` of the clique; the translation by `-(z % n)` moves it to `z / n * n`
    obtain ⟨z, hz, hmin⟩ : ∃ z ∈ L, ∀ x ∈ L, z ≤ x := ⟨L.min' hne, L.min'_mem hne, L.min'_le⟩
    have hs := C.mod_lt z
    have hz0 : H.shift (z % H.n) z = z / H.n * H.n := by
      rw [shift, subMod_self hs, Nat.add_zero]
    obtain ⟨I, hI, rows⟩ := S.exists_hood (z / H.n) (copy_lt (hL z hz))
    -- the other vertices become red neighbours of it in the same copy or later ones
    have hnb : ∀ x ∈ L.erase z, ∃ k < I.m, I.hood k = H.shift (z % H.n) x := fun x hx ↦ by
      have hx' := Finset.mem_of_mem_erase hx
      have h1 := C.red_shift hs (hred z hz x hx' (Finset.ne_of_mem_erase hx).symm)
      rw [hz0] at h1
      refine hI.hood_spec _ (C.shift_lt _ (hL x hx')) ?_ h1
      exact (Nat.mul_le_mul_right _ (Nat.div_le_div_right (hmin x hx'))).trans
        (Nat.le_add_right _ _)
    have hinj : Set.InjOn (H.shift (z % H.n)) (L.erase z : Finset ℕ) :=
      fun _ _ _ _ e ↦ C.shift_inj hs e
    have h1 := hI.card_le red_irrefl (fun _ _ _ _ ↦ C.red_comm _ _) rows
      (K := (L.erase z).image (H.shift (z % H.n)))
      (fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact hnb y hy)
      (fun x hx y hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
        exact C.red_shift hs (hred x' (Finset.mem_of_mem_erase hx') y' (Finset.mem_of_mem_erase hy')
          fun e ↦ hxy (by rw [e])))
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hz] at h1
    omega

end Checks
end Orbits
end RamseyBlocks
