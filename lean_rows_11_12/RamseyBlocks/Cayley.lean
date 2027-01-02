/-
Cayley graphs without large cliques.
-/
module

public import RamseyBlocks.Core
public import RamseyBlocks.Induced

@[expose] public section

/-!
# The graph `H` of the constant blue vertices

`H` is a Cayley graph on a product of three cyclic groups of orders `a`, `b` and `c`.  The element
`(x, y, z)` has the number `(x b + y) c + z`.  Two elements are joined in red if their difference is
not in the set `conn`.  A translation moves any vertex of a red clique to `0`, so it is enough to
search the graph of the red neighbours of `0` for a clique with one vertex less (`redBound`).
-/

namespace RamseyBlocks

open Search

/-! ## The group -/

/-- The difference of two residues modulo `n`. -/
def subMod (n x y : ℕ) : ℕ := (x + n - y) % n

/-- The difference of two elements of the product of cyclic groups of orders `a`, `b` and `c`. -/
def subNum (a b c x y : ℕ) : ℕ :=
  (subMod a (x / c / b) (y / c / b) * b + subMod b (x / c % b) (y / c % b)) * c +
    subMod c (x % c) (y % c)

theorem subMod_lt {n : ℕ} (hn : 0 < n) (x y : ℕ) : subMod n x y < n := Nat.mod_lt _ hn

theorem subMod_eq {n x y : ℕ} (hx : x < n) (hy : y < n) :
    subMod n x y = if y ≤ x then x - y else x + n - y := by
  unfold subMod
  split
  · rw [show x + n - y = (x - y) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem subMod_self {n x : ℕ} (hx : x < n) : subMod n x x = 0 := by
  rw [subMod_eq hx hx]
  simp

theorem subMod_zero {n x : ℕ} (hx : x < n) : subMod n x 0 = x := by
  rw [subMod_eq hx (by omega)]
  simp

theorem subMod_subMod {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    subMod n (subMod n x z) (subMod n y z) = subMod n x y := by
  have hn : 0 < n := by omega
  rw [subMod_eq (subMod_lt hn x z) (subMod_lt hn y z), subMod_eq hx hz, subMod_eq hy hz,
    subMod_eq hx hy]
  split_ifs <;> omega

/-- The three coordinates of a number. -/
theorem coord {b c u v w : ℕ} (hv : v < b) (hw : w < c) :
    ((u * b + v) * c + w) / c / b = u ∧ ((u * b + v) * c + w) / c % b = v ∧
      ((u * b + v) * c + w) % c = w := by
  have h1 : ((u * b + v) * c + w) / c = u * b + v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]

theorem coord_eta (b c x : ℕ) : (x / c / b * b + x / c % b) * c + x % c = x := by
  rw [Nat.div_add_mod', Nat.div_add_mod']

section Group

variable {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)

theorem fst_lt {x : ℕ} (hx : x < a * b * c) : x / c / b < a :=
  Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm b a]
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm c]))

include hb hc

theorem subNum_coord (x y : ℕ) : subNum a b c x y / c / b = subMod a (x / c / b) (y / c / b) ∧
    subNum a b c x y / c % b = subMod b (x / c % b) (y / c % b) ∧
      subNum a b c x y % c = subMod c (x % c) (y % c) :=
  coord (subMod_lt hb _ _) (subMod_lt hc _ _)

theorem subNum_lt {x : ℕ} (hx : x < a * b * c) (y : ℕ) : subNum a b c x y < a * b * c := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt (fst_lt hx)
  have h1 := subMod_lt ha (x / c / b) (y / c / b)
  have h2 := subMod_lt hb (x / c % b) (y / c % b)
  have h3 := subMod_lt hc (x % c) (y % c)
  unfold subNum
  generalize subMod a (x / c / b) (y / c / b) = u at h1 ⊢
  generalize subMod b (x / c % b) (y / c % b) = v at h2 ⊢
  generalize subMod c (x % c) (y % c) = w at h3 ⊢
  have h4 : (u + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
  have h5 : (u * b + v + 1) * c ≤ a * b * c := Nat.mul_le_mul_right c (by
    rw [Nat.add_mul] at h4
    omega)
  rw [Nat.add_mul (u * b + v) 1 c] at h5
  omega

theorem subNum_self {x : ℕ} (hx : x < a * b * c) : subNum a b c x x = 0 := by
  rw [subNum, subMod_self (fst_lt hx), subMod_self (Nat.mod_lt _ hb),
    subMod_self (Nat.mod_lt _ hc)]
  simp

theorem subNum_zero {x : ℕ} (hx : x < a * b * c) : subNum a b c x 0 = x := by
  rw [subNum, Nat.zero_div, Nat.zero_div, Nat.zero_mod, Nat.zero_mod,
    subMod_zero (fst_lt hx), subMod_zero (Nat.mod_lt _ hb), subMod_zero (Nat.mod_lt _ hc),
    coord_eta]

theorem subNum_subNum {x y z : ℕ} (hx : x < a * b * c) (hy : y < a * b * c) (hz : z < a * b * c) :
    subNum a b c (subNum a b c x z) (subNum a b c y z) = subNum a b c x y := by
  obtain ⟨x₁, x₂, x₃⟩ := subNum_coord (a := a) hb hc x z
  obtain ⟨y₁, y₂, y₃⟩ := subNum_coord (a := a) hb hc y z
  rw [subNum, x₁, x₂, x₃, y₁, y₂, y₃,
    subMod_subMod (fst_lt hx) (fst_lt hy) (fst_lt hz),
    subMod_subMod (Nat.mod_lt _ hb) (Nat.mod_lt _ hb) (Nat.mod_lt _ hb),
    subMod_subMod (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) (Nat.mod_lt _ hc), subNum]

theorem eq_of_subNum {x y : ℕ} (hx : x < a * b * c) (hy : y < a * b * c)
    (e : subNum a b c x y = 0) : x = y := by
  have h0 : 0 < a * b * c := by omega
  have h1 := subNum_subNum hb hc hx h0 hy
  have h2 := subNum_subNum hb hc hy h0 hy
  rw [e, subNum_zero hb hc hx] at h1
  rw [subNum_self hb hc hy, subNum_zero hb hc hy] at h2
  exact h1.symm.trans h2

end Group

/-! ## The graph -/

/-- A Cayley graph. -/
structure Cayley where
  /-- The orders of the cyclic groups. -/
  a : ℕ
  /-- The orders of the cyclic groups. -/
  b : ℕ
  /-- The orders of the cyclic groups. -/
  c : ℕ
  /-- The set of the blue differences. -/
  conn : ℕ

namespace Cayley

variable (H : Cayley)

/-- The number of vertices. -/
def h : ℕ := H.a * H.b * H.c

/-- The difference of two elements. -/
def sub (x y : ℕ) : ℕ := subNum H.a H.b H.c x y

/-- The red edges. -/
def red (x y : ℕ) : Bool :=
  decide (x < H.h) && decide (y < H.h) && (x != y && !H.conn.testBit (H.sub x y))

/-- What the kernel checks about the graph and the tables `I` for the red neighbours of `0`. -/
structure Checks (I : Induced) : Prop extends I.Checks H.red where
  b_pos : 0 < H.b
  c_pos : 0 < H.c
  conn_symm : ∀ d < H.h, H.conn.testBit (H.sub 0 d) = H.conn.testBit d
  hood_spec : ∀ x < H.h, H.red 0 x = true → ∃ i < I.m, I.hood i = x

variable {H}

theorem red_iff {x y : ℕ} : H.red x y = true ↔
    x < H.h ∧ y < H.h ∧ x ≠ y ∧ H.conn.testBit (H.sub x y) = false := by
  simp [red, and_assoc]

theorem red_irrefl (x : ℕ) : H.red x x = false := by simp [red]

namespace Checks

variable {I : Induced} (C : H.Checks I)
include C

theorem red_symm {x y : ℕ} (e : H.red x y = true) : H.red y x = true := by
  rw [red_iff] at e ⊢
  obtain ⟨hx, hy, hne, e⟩ := e
  refine ⟨hy, hx, hne.symm, ?_⟩
  have h1 : H.sub 0 (H.sub x y) = H.sub y x := by
    have := subNum_subNum C.b_pos C.c_pos hy hx hy
    rwa [subNum_self C.b_pos C.c_pos hy] at this
  rw [← h1, C.conn_symm (H.sub x y) (subNum_lt C.b_pos C.c_pos hx y), e]

theorem red_comm (x y : ℕ) : H.red x y = H.red y x :=
  Bool.eq_iff_iff.2 ⟨C.red_symm, C.red_symm⟩

/-- Translations preserve the red edges. -/
theorem red_sub {x y z : ℕ} (hz : z < H.h) (e : H.red x y = true) :
    H.red (H.sub x z) (H.sub y z) = true := by
  rw [red_iff] at e ⊢
  obtain ⟨hx, hy, hne, e⟩ := e
  have h1 : H.sub (H.sub x z) (H.sub y z) = H.sub x y := subNum_subNum C.b_pos C.c_pos hx hy hz
  refine ⟨subNum_lt C.b_pos C.c_pos hx z, subNum_lt C.b_pos C.c_pos hy z, fun e' ↦ hne ?_,
    by rw [h1, e]⟩
  refine eq_of_subNum C.b_pos C.c_pos hx hy (h1.symm.trans ?_)
  rw [e']
  exact subNum_self C.b_pos C.c_pos (subNum_lt C.b_pos C.c_pos hy z)

/-- **Red cliques of `H` have at most `t + 2` vertices**, if those of the red neighbours of `0` have
at most `t + 1`. -/
theorem redBound {t : ℕ} (rows : I.RowsDone H.red t 0 I.m) : RedBound H.h H.red (t + 2) where
  lt x y e := ⟨(red_iff.1 e).1, (red_iff.1 e).2.1⟩
  symm _ _ e := C.red_symm e
  irrefl := red_irrefl
  bound L hL hred := by
    classical
    rcases L.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    have hzh := hL z hz
    -- the other vertices of the clique, moved by `-z`, are red neighbours of `0`
    have hnb : ∀ x ∈ L.erase z, H.red 0 (H.sub x z) = true := fun x hx ↦ by
      have h1 := C.red_sub hzh (hred z hz x (Finset.mem_of_mem_erase hx)
        (Finset.ne_of_mem_erase hx).symm)
      rwa [show H.sub z z = 0 from subNum_self C.b_pos C.c_pos hzh] at h1
    have hadj : ∀ x ∈ L.erase z, ∀ y ∈ L.erase z, x ≠ y → H.red (H.sub x z) (H.sub y z) = true :=
      fun x hx y hy hxy ↦
        C.red_sub hzh (hred x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have hinj : Set.InjOn (fun x ↦ H.sub x z) (L.erase z : Finset ℕ) := by
      intro x hx y hy e
      by_contra hxy
      have h1 := hadj x hx y hy hxy
      rw [show H.sub x z = H.sub y z from e, red_irrefl] at h1
      exact Bool.false_ne_true h1
    have h1 := C.card_le red_irrefl (fun _ _ _ _ ↦ C.red_comm _ _) rows
      (K := (L.erase z).image fun x ↦ H.sub x z)
      (fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact C.hood_spec _ (red_iff.1 (hnb y hy)).2.1 (hnb y hy))
      (fun x hx y hy hxy ↦ by
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
        exact hadj x' hx' y' hy' fun e ↦ hxy (by rw [e]))
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hz] at h1
    omega

end Checks
end Cayley
end RamseyBlocks
