/-
The search may be cut further if the search for one first point is too long for one theorem: blocks of second points
(`run_second`), and the two sides of the first branching of the tree (`run_lr`).  Used by gen/gen_run.cpp for larger
drawings only.
-/
module

public import Row9.Check

set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

theorem low_zero (q u i : ℕ) (h : (q+1) ^^^ q = 2 ^ (u+1) - 1) (hi : i ≤ u) : ((q+1) &&& q).testBit i = false := by
  have := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show i < u + 1 by omega, decide_true] at this
  rw [Nat.testBit_and]
  cases h1 : (q+1).testBit i <;> cases h2 : q.testBit i <;> simp_all

theorem res_ne : ∀ u < 192, (2 ^ (u+1) - 1) % 197 ≠ 0 := by decide +kernel

/-- the converse of `loop_sound` -/
theorem loop_intro {R : ℕ → ℕ} {full : ℕ} {f : ℕ → ℕ → Bool} {E : ℕ} :
    ∀ fuel D m, m ≤ 192 → 192 < m + fuel → D < 2 ^ 192 → (∀ i < m, D.testBit i = false) →
      (∀ v, D.testBit v = true → f (2 ^ 576 * E + R (pos v)) full = true) → loop R full f E fuel D = true := by
  intro fuel
  induction fuel with
  | zero => intro D m h1 h2; omega
  | succ fuel ih =>
    intro D m hm hf hD hz h
    change Nat.rec (motive := fun _ => Bool) true (fun q _ => Nat.rec (motive := fun _ => Bool) false
      (fun r _ => Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
        (f ((E <<< 576) + R r) full)) (((q+1) ^^^ q) % 197)) D = true
    rcases D with _ | q
    · rfl
    · obtain ⟨u, hu, hx, -⟩ := low_bit q
      have hu' : u < 192 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (by omega)))] at hu
        exact absurd hu (by simp)
      have hmu : m ≤ u := by
        by_contra hc
        rw [hz u (by omega)] at hu
        exact absurd hu (by simp)
      change Nat.rec (motive := fun _ => Bool) false
        (fun r _ => Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
          (f ((E <<< 576) + R r) full)) (((q+1) ^^^ q) % 197) = true
      rw [hx]
      rcases hr : (2 ^ (u+1) - 1) % 197 with _ | r
      · exact absurd hr (res_ne u hu')
      change Bool.rec (motive := fun _ => Bool) false (loop R full f E fuel ((q+1) &&& q))
          (f ((E <<< 576) + R r) full) = true
      have hr : r = pos u := by unfold pos; rw [hr]; rfl
      rw [hr, Nat.shiftLeft_eq, Nat.mul_comm, h u hu]
      exact ih _ (u+1) (by omega) (by omega) (lt_of_le_of_lt Nat.and_le_left hD)
        (fun i hi => low_zero q u i hx (by omega))
        fun v hv => h v (by rw [Nat.testBit_and, Bool.and_eq_true] at hv; exact hv.1)

/-- If every point of `D` lies in a set for which the search has the value `true`, it has the value `true` for `D`. -/
theorem run_union {R : ℕ → ℕ} {full : ℕ} {chk : ℕ → ℕ → ℕ → Bool} {E : ℕ} : ∀ (T : Tree) (D : ℕ), D ≠ 0 → D < 2 ^ 192 →
    (∀ u, D.testBit u = true → ∃ S, S.testBit u = true ∧ run R full chk T E S = true) → run R full chk T E D = true := by
  intro T
  induction T with
  | leaf w t r =>
    intro D h0 _ h
    obtain ⟨u, hu⟩ := Nat.exists_testBit_of_ne_zero h0
    obtain ⟨S, -, hS⟩ := h u hu
    exact hS
  | both a b iha ihb =>
    intro D h0 hD h
    have h1 := iha D h0 hD fun u hu => by
      obtain ⟨S, h1, h2⟩ := h u hu
      exact ⟨S, h1, (and_true_of (a := run R full chk a E S) (b := run R full chk b E S) h2).1⟩
    have h2 := ihb D h0 hD fun u hu => by
      obtain ⟨S, h1, h2⟩ := h u hu
      exact ⟨S, h1, (and_true_of (a := run R full chk a E S) (b := run R full chk b E S) h2).2⟩
    change Bool.rec (motive := fun _ => Bool) false (run R full chk b E D) (run R full chk a E D) = true
    rw [h1]; exact h2
  | meet k a ih =>
    intro D _ hD h
    change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk a E (Nat.succ m)) (D &&& (E >>> k)) = true
    rcases he : D &&& (E >>> k) with _ | m
    · rfl
    · change run R full chk a E (m+1) = true
      rw [← he]
      refine ih _ (by rw [he]; exact Nat.succ_ne_zero m) (lt_of_le_of_lt Nat.and_le_left hD) fun u hu => ?_
      rw [Nat.testBit_and, Bool.and_eq_true] at hu
      obtain ⟨S, h1, h2⟩ := h u hu.1
      have h3 : (S &&& (E >>> k)).testBit u = true := by rw [Nat.testBit_and, h1, hu.2]; rfl
      refine ⟨_, h3, ?_⟩
      change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk a E (Nat.succ m)) (S &&& (E >>> k)) = true at h2
      rcases he : S &&& (E >>> k) with _ | m
      · rw [he] at h3; simp at h3
      · rw [he] at h2; exact h2
  | pick a ih =>
    intro D _ hD h
    change loop R full (run R full chk a) E 200 D = true
    refine loop_intro 200 D 0 (by omega) (by omega) hD (fun i hi => by omega) fun v hv => ?_
    obtain ⟨S, h1, h2⟩ := h v hv
    exact loop_sound 200 S h2 v h1

/-- what is done after the first point is placed -/
def child : Tree → Tree
  | .pick a => a
  | T => T

/-- The search with the first point `v`, from the searches with the first point `v` and the second one in a set of the
list `B`. -/
theorem run_second {n A : ℕ} {chk : ℕ → ℕ → ℕ → Bool} {a : Tree} (v : ℕ) (B : List ℕ) (hn : 0 < n ∧ n ≤ 192) (hv : v < 192)
    (c : ∀ u < n, ∃ S ∈ B, S.testBit u = true)
    (h : ∀ S ∈ B, run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk a (recd n A v) S = true) :
    run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk (.pick a) 0 (2 ^ (v+1) - 2 ^ v) = true := by
  rw [show 2 ^ (v+1) - 2 ^ v = 2 ^ v by rw [pow_succ]; omega]
  change loop _ _ (run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk a) 0 200 (2 ^ v) = true
  refine loop_intro 200 _ 0 (by omega) (by omega) (Nat.pow_lt_pow_right (by decide) hv) (fun i hi => by omega) fun w hw => ?_
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
  subst hw
  rw [vtx_pos v hv, Nat.mul_zero, Nat.zero_add]
  have h2 : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn.1
    simpa using this
  refine run_union a _ (by omega) (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (n := 2) (by decide) hn.2)) fun u hu => ?_
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hu
  obtain ⟨S, h1, h2⟩ := c u hu
  exact ⟨S, h2, h S h1⟩

/-- the tree with the first alternative only at the first branching -/
noncomputable def left (T : Tree) : Tree :=
  Tree.rec (motive := fun _ => Tree) (fun w t r => .leaf w t r) (fun a _ _ _ => a) (fun k _ ih => .meet k ih) (fun _ ih => .pick ih) T

/-- the tree with the second alternative only at the first branching -/
noncomputable def right (T : Tree) : Tree :=
  Tree.rec (motive := fun _ => Tree) (fun w t r => .leaf w t r) (fun _ b _ _ => b) (fun k _ ih => .meet k ih) (fun _ ih => .pick ih) T

theorem run_lr {R : ℕ → ℕ} {full : ℕ} {chk : ℕ → ℕ → ℕ → Bool} (hf : full < 2 ^ 192) : ∀ {T : Tree} {E D : ℕ}, D < 2 ^ 192 →
    run R full chk (left T) E D = true → run R full chk (right T) E D = true → run R full chk T E D = true := by
  intro T
  induction T with
  | leaf w t r => exact fun _ h _ => h
  | both a b iha ihb =>
    intro E D _ (h1 : run R full chk a E D = true) (h2 : run R full chk b E D = true)
    change Bool.rec (motive := fun _ => Bool) false (run R full chk b E D) (run R full chk a E D) = true
    rw [h1]; exact h2
  | meet k a ih =>
    intro E D hD h1 h2
    change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk (left a) E (Nat.succ m)) (D &&& (E >>> k)) = true at h1
    change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk (right a) E (Nat.succ m)) (D &&& (E >>> k)) = true at h2
    change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk a E (Nat.succ m)) (D &&& (E >>> k)) = true
    have hlt : D &&& (E >>> k) < 2 ^ 192 := lt_of_le_of_lt Nat.and_le_left hD
    rcases he : D &&& (E >>> k) with _ | m
    · rfl
    · rw [he] at h1 h2 hlt
      exact ih hlt h1 h2
  | pick a ih =>
    intro E D hD h1 h2
    change loop R full (run R full chk (left a)) E 200 D = true at h1
    change loop R full (run R full chk (right a)) E 200 D = true at h2
    change loop R full (run R full chk a) E 200 D = true
    exact loop_intro 200 D 0 (by omega) (by omega) hD (fun i hi => by omega) fun v hv =>
      ih hf (loop_sound 200 D h1 v hv) (loop_sound 200 D h2 v hv)

end Row9.Blue
