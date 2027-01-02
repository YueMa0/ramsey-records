/-
A shared search for ordered patterns in a drawing, made for Lean's kernel.

The search places points one after the other.  A point `v` of the drawing has a record `recd n A v` of 576 bits: its
row in the matrix, the points `≥ v` and the points `≤ v`, 192 bits each.  The records of the points placed so far
stand in one number `E`, the newest one lowest; `D` is the set of the points that may be placed next.  A `Tree` lists
what is done: cut `D` down by a part of a record (`meet`), place a point of `D` in all possible ways (`pick`), do two
things (`both`), check a complete placement (`leaf`).  Everything is written with `Nat.land`, `Nat.shiftRight`, ...
and with recursors, because these are the steps the kernel does directly.  The lowest point of `Q = q+1` is found as
in the search of R924: `Q ^^^ q = 2^(v+1)-1`, and this number modulo 197 belongs to one `v < 192` only.
-/
module

public import Row9.Bits

set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

inductive Tree : Type
  | leaf (w t r : ℕ) : Tree
  | both (a b : Tree) : Tree
  | meet (k : ℕ) (a : Tree) : Tree
  | pick (a : Tree) : Tree

/-- the record of the point `v`: its row, the points `≥ v`, the points `≤ v` -/
def recd (n A v : ℕ) : ℕ :=
  Nat.lor (bitRow n A v) (Nat.lor (Nat.shiftLeft (Nat.xor (Nat.sub (Nat.pow 2 192) 1) (Nat.sub (Nat.pow 2 v) 1)) 192)
    (Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.succ v)) 1) 384))

/-- the place in the tables that belongs to the point `v` -/
def pos (v : ℕ) : ℕ := (2 ^ (v+1) - 1) % 197 - 1

/-- `v` as a function of `pos v`, 8 bits each -/
def PT : ℕ := 0x61625263ba532f6443bb7e547a30ab653c4437bc207f15554f7b343185ac2a666f3d88455d386bbd0b21af809c16a35600502d7ca9351332288669ada12b11670f70723e068974468e5e40394c6c08be250c8b2295b07681989d48171ba49057b3006051b92e427d79aa3b361f144e3384296e875c6a0aae9ba2002ca8122768a0100e7105738d3f4b07248a947597471a8fb25fb841783a1e4d836d5b099abfa7269f0d048c4a23939619b1b7771d825a99a69e03499218b61c59a50291b55801b400

def vtx (r : ℕ) : ℕ := Nat.land (Nat.shiftRight PT (Nat.mul 8 r)) 255

/-- all ways to place a point of `D` -/
noncomputable def loop (R : ℕ → ℕ) (full : ℕ) (f : ℕ → ℕ → Bool) (E fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih D => Nat.rec (motive := fun _ => Bool) true
      (fun q _ => Nat.rec (motive := fun _ => Bool) false
        (fun r _ => Bool.rec (motive := fun _ => Bool) false
          (ih (Nat.land (Nat.succ q) q)) (f (Nat.add (Nat.shiftLeft E 576) (R r)) full))
        (Nat.mod (Nat.xor (Nat.succ q) q) 197)) D) fuel

noncomputable def run (R : ℕ → ℕ) (full : ℕ) (chk : ℕ → ℕ → ℕ → Bool) (T : Tree) : ℕ → ℕ → Bool :=
  Tree.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun w _ r E _ => chk w r E)
    (fun _ _ iha ihb E D => Bool.rec (motive := fun _ => Bool) false (ihb E D) (iha E D))
    (fun k _ ih E D => Nat.rec (motive := fun _ => Bool) true (fun m _ => ih E (Nat.succ m))
      (Nat.land D (Nat.shiftRight E k)))
    (fun _ ih E D => loop R full ih E 200 D) T

/-! ### Correctness of the search -/

theorem xor_two (a b : ℕ) : (2*a) ^^^ (2*b+1) = 2*(a ^^^ b) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.xor_div_two, show 2*a/2 = a by omega,
      show (2*b+1)/2 = b by omega, show (2*(a ^^^ b) + 1)/2 = a ^^^ b by omega]

theorem low_bit : ∀ q : ℕ, ∃ v, (q+1).testBit v = true ∧ (q+1) ^^^ q = 2 ^ (v+1) - 1 ∧
    ∀ u, u ≠ v → (q+1).testBit u = true → ((q+1) &&& q).testBit u = true := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain ⟨a, h | h⟩ : ∃ a, q = 2*a ∨ q = 2*a+1 := ⟨q/2, by omega⟩
    · refine ⟨0, by subst h; simp [Nat.testBit_zero], ?_, ?_⟩
      · subst h
        rw [Nat.xor_comm, xor_two]; simp
      · intro u hu h1
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
        rw [Nat.testBit_and, h1, Bool.true_and, h]
        rw [h, Nat.testBit_succ, show (2*a+1)/2 = a by omega] at h1
        rw [Nat.testBit_succ, show 2*a/2 = a by omega]; exact h1
    · obtain ⟨v, hv, hx, hr⟩ := ih a (by omega)
      refine ⟨v+1, ?_, ?_, ?_⟩
      · rw [show q + 1 = 2*(a+1) by omega, Nat.testBit_succ]; simpa using hv
      · rw [show q + 1 = 2*(a+1) by omega, h, xor_two, hx, pow_succ 2 (v+1)]
        have := Nat.one_le_two_pow (n := v+1)
        omega
      · intro u hu h1
        rw [show q + 1 = 2*(a+1) by omega] at h1 ⊢
        cases u with
        | zero => simp at h1
        | succ u =>
          rw [Nat.testBit_succ, show 2*(a+1)/2 = a+1 by omega] at h1
          have := hr u (fun e => hu (by rw [e])) h1
          rw [Nat.testBit_and] at this ⊢
          rw [Nat.testBit_succ, Nat.testBit_succ, show 2*(a+1)/2 = a+1 by omega, h,
            show (2*a+1)/2 = a by omega]
          exact this

theorem loop_sound {R : ℕ → ℕ} {full : ℕ} {f : ℕ → ℕ → Bool} {E : ℕ} :
    ∀ fuel D, loop R full f E fuel D = true → ∀ v, D.testBit v = true →
      f (2 ^ 576 * E + R (pos v)) full = true := by
  intro fuel
  induction fuel with
  | zero => intro D h; exact absurd h (by simp [loop])
  | succ fuel ih =>
    intro D h v hv
    change Nat.rec (motive := fun _ => Bool) true (fun q _ => Nat.rec (motive := fun _ => Bool) false
      (fun r _ => Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
        (f ((E <<< 576) + R r) full)) (((q+1) ^^^ q) % 197)) D = true at h
    rcases D with _ | q
    · simp at hv
    · obtain ⟨u, hu, hx, hrest⟩ := low_bit q
      change Nat.rec (motive := fun _ => Bool) false
        (fun r _ => Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
          (f ((E <<< 576) + R r) full)) (((q+1) ^^^ q) % 197) = true at h
      rw [hx] at h
      rcases hr : (2 ^ (u+1) - 1) % 197 with _ | r
      · rw [hr] at h; exact absurd h (by simp)
      rw [hr] at h
      change Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
          (f ((E <<< 576) + R r) full) = true at h
      have hr : r = pos u := by unfold pos; rw [hr]; rfl
      rw [hr, Nat.shiftLeft_eq, Nat.mul_comm] at h
      rcases hs : f (2 ^ 576 * E + R (pos u)) full with _ | _
      · rw [hs] at h; exact absurd h (by simp)
      rw [hs] at h
      change loop R full f E fuel ((q+1) &&& q) = true at h
      by_cases e : v = u
      · rw [e]; exact hs
      · exact ih _ h v (hrest v e hv)

theorem vtx_pos : ∀ v < 192, vtx (pos v) = v := by decide +kernel

/-! ### The records -/

theorem recd_lt {n A v : ℕ} (hn : n ≤ 192) (hv : v < 192) : recd n A v < 2 ^ 576 := by
  have h1 : bitRow n A v < 2 ^ 576 :=
    lt_of_lt_of_le (bitRow_lt n A v) (Nat.pow_le_pow_right (by decide) (by omega))
  refine Nat.or_lt_two_pow h1 (Nat.or_lt_two_pow ?_ ?_)
  · change (((2 ^ 192 - 1) ^^^ (2 ^ v - 1)) <<< 192) < 2 ^ 576
    have h : (2 ^ 192 - 1) ^^^ (2 ^ v - 1) < 2 ^ 192 := by
      refine Nat.xor_lt_two_pow (by decide) ?_
      have := Nat.pow_le_pow_right (n := 2) (by decide) hv.le
      have := Nat.two_pow_pos v
      omega
    rw [Nat.shiftLeft_eq, show (576 : ℕ) = 384 + 192 from rfl, pow_add 2 384 192]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide)))
      (Nat.two_pow_pos _)
  · change ((2 ^ (v+1) - 1) <<< 384) < 2 ^ 576
    have h : 2 ^ (v+1) - 1 < 2 ^ 192 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show v + 1 ≤ 192 by omega)
      have := Nat.two_pow_pos (v+1)
      omega
    rw [Nat.shiftLeft_eq, show (576 : ℕ) = 192 + 384 from rfl, pow_add 2 192 384]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)

theorem recd_bit (n A v y : ℕ) : (recd n A v).testBit y =
    ((bitRow n A v).testBit y || ((decide (192 ≤ y) && (decide (y - 192 < 192) ^^ decide (y - 192 < v))) ||
      (decide (384 ≤ y) && decide (y - 384 < v + 1)))) := by
  change (bitRow n A v ||| ((((2 ^ 192 - 1) ^^^ (2 ^ v - 1)) <<< 192) ||| ((2 ^ (v+1) - 1) <<< 384))).testBit y = _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]

theorem bitRow_high {n A x y : ℕ} (h : n ≤ y) : (bitRow n A x).testBit y = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitRow_lt n A x) (Nat.pow_le_pow_right (by decide) h))

section
variable {n A v y : ℕ} (hn : n ≤ 192) (hy : y < 192)
include hy

theorem recd_adj : (recd n A v).testBit y = (bitRow n A v).testBit y := by
  rw [recd_bit]
  simp [show ¬ 192 ≤ y by omega, show ¬ 384 ≤ y by omega]

include hn

theorem recd_ge : (recd n A v).testBit (192 + y) = decide (v ≤ y) := by
  rw [recd_bit, bitRow_high (by omega)]
  by_cases h : y < v
  · simp [show ¬ 384 ≤ 192 + y by omega, hy, h]
  · simp [show ¬ 384 ≤ 192 + y by omega, hy, h, Nat.le_of_not_lt h]

theorem recd_le : (recd n A v).testBit (384 + y) = decide (y ≤ v) := by
  rw [recd_bit, bitRow_high (by omega)]
  have h1 : ¬ (384 + y - 192 < 192) := by omega
  by_cases h : y ≤ v
  · simp [h, show y < v + 1 by omega]
  · simp [h, show ¬ y < v + 1 by omega]
    omega

end

/-! ### The number made of the records of the placed points -/

/-- the points `ys 0, ..., ys (d-1)` are placed -/
def env (n A : ℕ) (ys : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 2 ^ 576 * env n A ys d + recd n A (ys d)

theorem env_bit {n A : ℕ} {ys : ℕ → ℕ} (hn : n ≤ 192) :
    ∀ d, (∀ i < d, ys i < 192) → ∀ i < d, ∀ b < 576,
      (env n A ys d).testBit (576 * i + b) = (recd n A (ys (d - 1 - i))).testBit b := by
  intro d
  induction d with
  | zero => intro _ i hi; omega
  | succ d ih =>
    intro hy i hi b hb
    rw [env, Nat.testBit_two_pow_mul_add _ (recd_lt hn (hy d (by omega)))]
    rcases i with _ | i
    · rw [ite_eq_left (by omega)]; simp
    · rw [ite_eq_right (by omega), show 576 * (i+1) + b - 576 = 576 * i + b by omega,
        ih (fun i hi => hy i (by omega)) i (by omega) b hb, show d + 1 - 1 - (i + 1) = d - 1 - i by omega]

end Row9.Blue
