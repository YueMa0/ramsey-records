/-
The word theorem: a clean word of nine relaxed labels that begins with the label 0, or the word with the two indices
exchanged, stands in the table `wordTree`.  The kernel goes through all words, split by the second and third letter.
-/
module

public import Row9.WordTable

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

/-- the follow-up labels after the first letter 0 -/
noncomputable def U0 : ℕ := sp (miss 0) 1

noncomputable def f1 (p : ℕ) : ℕ := Nat.land (Nat.shiftRight U0 (Nat.mul 9 p)) 511

/-- all words that begin with `0, p, q` -/
noncomputable def st (p q : ℕ) : Bool :=
  kid (enum wordTree 6) 2 (Nat.lor U0 (sp (miss p) (Nat.pow 2 1))) (Nat.lor 0 (sp (f1 p) (Nat.pow 2 1)))
    (Nat.lor 0 (Nat.lor (sp (f1 p) (Nat.pow 2 1)) (Nat.land (bpL places (f1 p) 0) UT)))
    (Nat.add 0 (Nat.mul p (Nat.pow 16 1))) (Nat.add 0 (Nat.mul (exch p) (Nat.pow 16 1))) q

theorem st00 : allOf (st 0) [0, 1, 2] = true := by decide +kernel
theorem st01 : allOf (st 0) [3, 4, 5] = true := by decide +kernel
theorem st02 : allOf (st 0) [6, 7, 8] = true := by decide +kernel
theorem st10 : allOf (st 1) [0, 1, 2] = true := by decide +kernel
theorem st11 : allOf (st 1) [3, 4, 5] = true := by decide +kernel
theorem st12 : allOf (st 1) [6, 7, 8] = true := by decide +kernel
theorem st20 : allOf (st 2) [0, 1, 2] = true := by decide +kernel
theorem st21 : allOf (st 2) [3, 4, 5] = true := by decide +kernel
theorem st22 : allOf (st 2) [6, 7, 8] = true := by decide +kernel
theorem st30 : allOf (st 3) [0, 1, 2] = true := by decide +kernel
theorem st31 : allOf (st 3) [3, 4, 5] = true := by decide +kernel
theorem st32 : allOf (st 3) [6, 7, 8] = true := by decide +kernel
theorem st40 : allOf (st 4) [0, 1, 2] = true := by decide +kernel
theorem st41 : allOf (st 4) [3, 4, 5] = true := by decide +kernel
theorem st42 : allOf (st 4) [6, 7, 8] = true := by decide +kernel
theorem st50 : allOf (st 5) [0, 1, 2] = true := by decide +kernel
theorem st51 : allOf (st 5) [3, 4, 5] = true := by decide +kernel
theorem st52 : allOf (st 5) [6, 7, 8] = true := by decide +kernel
theorem st60 : allOf (st 6) [0, 1, 2] = true := by decide +kernel
theorem st61 : allOf (st 6) [3, 4, 5] = true := by decide +kernel
theorem st62 : allOf (st 6) [6, 7, 8] = true := by decide +kernel
theorem st70 : allOf (st 7) [0, 1, 2] = true := by decide +kernel
theorem st71 : allOf (st 7) [3, 4, 5] = true := by decide +kernel
theorem st72 : allOf (st 7) [6, 7, 8] = true := by decide +kernel
theorem st80 : allOf (st 8) [0, 1, 2] = true := by decide +kernel
theorem st81 : allOf (st 8) [3, 4, 5] = true := by decide +kernel
theorem st82 : allOf (st 8) [6, 7, 8] = true := by decide +kernel

theorem st_true : ∀ p < 9, ∀ q < 9, st p q = true := by
  have key : ∀ p, allOf (st p) [0, 1, 2] = true → allOf (st p) [3, 4, 5] = true → allOf (st p) [6, 7, 8] = true →
      ∀ q < 9, st p q = true := by
    intro p h1 h2 h3 q hq
    have : q ∈ [0, 1, 2] ∨ q ∈ [3, 4, 5] ∨ q ∈ [6, 7, 8] := by simp; omega
    rcases this with h | h | h
    · exact allOf_eq h1 q h
    · exact allOf_eq h2 q h
    · exact allOf_eq h3 q h
  intro p hp
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 0 st00 st01 st02
  · exact key 1 st10 st11 st12
  · exact key 2 st20 st21 st22
  · exact key 3 st30 st31 st32
  · exact key 4 st40 st41 st42
  · exact key 5 st50 st51 st52
  · exact key 6 st60 st61 st62
  · exact key 7 st70 st71 st72
  · exact key 8 st80 st81 st82

theorem allOf_intro {P : ℕ → Bool} : ∀ {l : List ℕ}, (∀ j ∈ l, P j = true) → allOf P l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons i l ih =>
    intro h
    change Bool.rec (motive := fun _ => Bool) false (allOf P l) (P i) = true
    rw [h i List.mem_cons_self]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem enum_succ {W : WTree} {m d U A Q c e : ℕ} (h : ∀ q < 9, kid (enum W m) d U A Q c e q = true) :
    enum W (m+1) d U A Q c e = true := by
  change (force U fun U => force A fun A => force Q fun Q =>
    allOf (fun q => kid (enum W m) d U A Q c e q) places) = true
  rw [force_eq, force_eq, force_eq]
  have mem : ∀ i ∈ places, i < 9 := by decide
  exact allOf_intro fun q hq => h q (mem q hq)

theorem kid_intro {next : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d U A Q c e q : ℕ}
    (hz : Nat.land Q (sp (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511) (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511)) = 0)
    (h : next (Nat.succ d) (Nat.lor U (sp (miss q) (Nat.pow 2 d)))
      (Nat.lor A (sp (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511) (Nat.pow 2 d)))
      (Nat.lor Q (Nat.lor (sp (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511) (Nat.pow 2 d))
        (Nat.land (bpL places (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511) A) UT)))
      (Nat.add c (Nat.mul q (Nat.pow 16 d))) (Nat.add e (Nat.mul (exch q) (Nat.pow 16 d))) = true) :
    kid next d U A Q c e q = true := by
  unfold kid
  rw [force_eq, hz]
  exact h

theorem enum_true : enum wordTree 8 1 U0 0 0 0 0 = true :=
  enum_succ fun p hp => kid_intro (Nat.zero_and _) (enum_succ (st_true p hp))

/-- A clean word that begins with 0, or the exchanged word, stands in the table. -/
theorem word_mem {r : ℕ → ℕ} (hr : Clean r) (h0 : r 0 = 0) :
    ∃ w, InT w wordTree ∧ ((∀ j < 9, dig w j = r j) ∨ ∀ j < 9, dig w j = exch (r j)) := by
  have hi : Inv r 1 U0 0 0 0 0 := by
    refine ⟨fun b hb => ?_, fun b hb => by simp at hb, fun b hb => by simp at hb, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := sp_bit (by decide) hb
      have h4 : b % 9 = 0 := two_pow_bit (d := 0) h3
      rw [h4, h0]
      exact ⟨by decide, miss_bit 0 (by decide) _ h1 h2⟩
    · simp [code, h0]
    · simp [code, h0, exch]
  have lt16 : ∀ q < 9, exch q < 16 := by decide
  rcases enum_sound hr 8 1 U0 0 0 0 0 rfl hi enum_true with h | h
  · exact ⟨_, h, Or.inl (code_dig 9 fun j hj => by have := hr.lt j hj; omega)⟩
  · exact ⟨_, h, Or.inr (code_dig 9 fun j hj => lt16 _ (hr.lt j hj))⟩

end Row9.Blue
