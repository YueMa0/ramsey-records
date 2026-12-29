/- A clique search on bit masks, cheap for the kernel.  A set of vertices is a natural number,
   `row x` is the neighbourhood of x.  The top vertex is `Nat.log2`, and matching on the mask
   forces its evaluation.  No assumption on the graph is made. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
namespace RamseyRecords.Bit
open Finset

/-- `f` is asked about the neighbours of x below x, for every x in the mask m. -/
def scan (f : ℕ → Bool) (row : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _+1, 0 => true
  | t+1, p+1 => f (((p+1) % 2^(p+1).log2) &&& row (p+1).log2) && scan f row t ((p+1) % 2^(p+1).log2)

/-- true means: no clique with k vertices inside the mask. -/
def srch (row : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | k+1 => scan (srch row k) row 64

def Cl (row : ℕ → ℕ) (Q : Finset ℕ) := ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (row x).testBit y = true

theorem below {m x : ℕ} (h : m.testBit x = true) (ne : x ≠ m.log2) :
    (m % 2^m.log2).testBit x = true := by
  have le : x ≤ m.log2 := by
    by_contra! gt
    have big : m < 2^x := lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) gt)
    rw [Nat.testBit_lt_two_pow big] at h
    cases h
  rw [Nat.testBit_mod_two_pow]
  simp [h,lt_of_le_of_ne le ne]

theorem scan_ok {row : ℕ → ℕ} {f : ℕ → Bool} {k : ℕ}
    (hf : ∀ m, f m = true → ∀ Q : Finset ℕ, (∀ x ∈ Q, m.testBit x = true) → Cl row Q → Q.card < k)
    (t m : ℕ) (test : scan f row t m = true) (Q : Finset ℕ)
    (inc : ∀ x ∈ Q, m.testBit x = true) (q : Cl row Q) : Q.card < k+1 := by
  induction t generalizing m Q with
  | zero => simp [scan] at test
  | succ t ih =>
    cases m with
    | zero =>
      have e : Q = ∅ := eq_empty_of_forall_notMem (fun x hx => by simpa using inc x hx)
      simp [e]
    | succ p =>
      rw [scan,Bool.and_eq_true] at test
      by_cases hx : (p+1).log2 ∈ Q
      · have sub : ∀ y ∈ Q.erase (p+1).log2,
            (((p+1) % 2^(p+1).log2) &&& row (p+1).log2).testBit y = true := by
          intro y hy
          obtain ⟨ne,h⟩ := mem_erase.mp hy
          rw [Nat.testBit_and,below (inc y h) ne,q _ hx _ h ne.symm]
          rfl
        have s := hf _ test.1 (Q.erase (p+1).log2) sub
          (fun x a y b => q x (mem_of_mem_erase a) y (mem_of_mem_erase b))
        rw [card_erase_of_mem hx] at s
        omega
      · exact ih _ test.2 Q (fun y hy => below (inc y hy) (fun e => hx (e ▸ hy))) q

theorem srch_ok {row : ℕ → ℕ} (k m : ℕ) (test : srch row k m = true) (Q : Finset ℕ)
    (inc : ∀ x ∈ Q, m.testBit x = true) (q : Cl row Q) : Q.card < k := by
  induction k generalizing m Q with
  | zero => simp [srch] at test
  | succ k ih => exact scan_ok (fun m h Q => ih m h Q) 64 m test Q inc q

end RamseyRecords.Bit
