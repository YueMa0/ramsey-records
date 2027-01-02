/-
Independence numbers of triangle-free graphs without layers, by branching with a matching bound.

The points have places `0, 1, ..., n - 1`; the row of a place is the set of its neighbours, and sets of places are numbers.
`greedy` takes the lowest free place `u` and, if there is one, its lowest free neighbour `w`; an independent set has at most
one of these two places.  If `k` such steps use up the free places, every independent set of free places has at most `k`
points.  `solve` branches on the lowest free place where this bound is not enough.  Where the bound is tried (`try'`) is
only a question of speed.  For a set `q + 1` the lowest place `v` is known from `(q + 1) ^^^ q = 2 ^ (v + 1) - 1`; this
number modulo 197 (different for all `v < 196`) is the place of the row of `v` in the table, as in L15's Engine.lean.
-/
module

public import Row9.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Row9.Plain

open Finset

/-! ### The search, written for the kernel -/

/-- where the row of the place `v` stands -/
def key (v : ℕ) : ℕ := (2 ^ (v + 1) - 1) % 197

/-- at most `k` steps, each of them removes one free place, or two joined ones -/
noncomputable def greedy (row : ℕ → ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun F => Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) F)
    (fun _ ih F => Nat.rec (motive := fun _ => Bool) true
      (fun q _ => Nat.rec (motive := fun _ => Bool)
        (ih (Nat.land (Nat.succ q) q))
        (fun m _ => ih (Nat.xor (Nat.land (Nat.succ q) q) (Nat.xor (Nat.succ m) (Nat.land (Nat.succ m) m))))
        (Nat.land (row (Nat.mod (Nat.xor (Nat.succ q) q) 197)) (Nat.land (Nat.succ q) q))) F)

/-- at most `k` independent places among the free places `F` -/
noncomputable def solve (row : ℕ → ℕ) (try' : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih F k => Nat.rec (motive := fun _ => Bool) true
      (fun q _ => Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => Bool) false
            (fun j _ => ih (Nat.xor (Nat.land (Nat.succ q) q)
              (Nat.land (row (Nat.mod (Nat.xor (Nat.succ q) q) 197)) (Nat.land (Nat.succ q) q))) j) k)
          (ih (Nat.land (Nat.succ q) q) k))
        true
        (Bool.rec (motive := fun _ => Bool) false (greedy row k (Nat.succ q)) (try' (Nat.succ q) k))) F)

/-- the last step of `ones` -/
def ones4 (b : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.add b (Nat.shiftRight b 4)) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f) 255

def ones2 (a : ℕ) : ℕ :=
  ones4 (Nat.add (Nat.land a 0x333333333333333333333333333333333333333333333333)
    (Nat.land (Nat.shiftRight a 2) 0x333333333333333333333333333333333333333333333333))

/-- the number of ones (up to 192 binary digits) -/
def ones (x : ℕ) : ℕ :=
  ones2 (Nat.sub x (Nat.land (Nat.shiftRight x 1) 0x555555555555555555555555555555555555555555555555))

/-- where the matching bound is tried -/
def few (t F k : ℕ) : Bool := Nat.ble (Nat.add (ones F) t) (Nat.mul 2 k)

/-- the states where the branching stops (`stop`, or after `d` branchings), in front of `l` -/
def front (row : ℕ → ℕ) (stop : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, F, k, l => (F, k) :: l
  | _ + 1, 0, _, l => l
  | _ + 1, q + 1, 0, l => (q + 1, 0) :: l
  | d + 1, q + 1, j + 1, l =>
    bif stop (q + 1) (j + 1) then (q + 1, j + 1) :: l
    else front row stop d (((q + 1) &&& q) ^^^ (row (((q + 1) ^^^ q) % 197) &&& ((q + 1) &&& q))) j
      (front row stop d ((q + 1) &&& q) (j + 1) l)

/-- at most `m` free places -/
def small (m F _k : ℕ) : Bool := Nat.ble (ones F) m

/-- entry `k` of a table with eight binary digits for every entry -/
def tab8 (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 k)) 255

/-- the row in the line `p` of the matrix `Q` (and more digits above it) -/
def rowOf (n Q p : ℕ) : ℕ := Nat.shiftRight Q (Nat.mul n p)

/-! ### The lowest place of a set (the lemma `low_bit` of L15's Engine.lean) -/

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

/-! ### Correctness -/

/-- no two places of `K` are joined -/
def Ind (row : ℕ → ℕ) (K : Finset ℕ) : Prop := ∀ i ∈ K, ∀ j ∈ K, (row (key i)).testBit j = false

/-- the places of `K` belong to `F` -/
def In (K : Finset ℕ) (F : ℕ) : Prop := ∀ i ∈ K, F.testBit i = true

/-- at most `k` independent places in `F` -/
def AtMost (row : ℕ → ℕ) (F k : ℕ) : Prop := ∀ K, Ind row K → In K F → K.card ≤ k

/-- `G` has all places of `F`, perhaps without `u` -/
def Less (F G u : ℕ) : Prop := ∀ i, i ≠ u → F.testBit i = true → G.testBit i = true

variable {row : ℕ → ℕ}

theorem atMost_zero (k : ℕ) : AtMost row 0 k := fun K _ h => by
  have : K = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa using h i hi
  rw [this]; exact Nat.zero_le _

theorem Ind.erase {K : Finset ℕ} (h : Ind row K) (u : ℕ) : Ind row (K.erase u) :=
  fun i hi j hj => h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)

theorem In.erase {K : Finset ℕ} {F G u : ℕ} (h : In K F) (l : Less F G u) : In (K.erase u) G :=
  fun i hi => l i (ne_of_mem_erase hi) (h i (mem_of_mem_erase hi))

theorem card_le_erase (K : Finset ℕ) (u : ℕ) : K.card ≤ (K.erase u).card + 1 := by
  have := pred_card_le_card_erase (s := K) (a := u); omega

theorem AtMost.single {F G k u : ℕ} (l : Less F G u) (h : AtMost row G k) : AtMost row F (k + 1) := fun K hK hF =>
  (card_le_erase K u).trans (Nat.add_le_add_right (h _ (hK.erase u) (hF.erase l)) 1)

theorem AtMost.pair {F G G' k u w : ℕ} (l : Less F G u) (l' : Less G G' w) (hw : (row (key u)).testBit w = true)
    (h : AtMost row G' k) : AtMost row F (k + 1) := fun K hK hF => by
  have h1 := h _ ((hK.erase u).erase w) ((hF.erase l).erase l')
  by_cases hu : u ∈ K
  · have : w ∉ K.erase u := fun h' => by simpa [hw] using hK u hu w (mem_of_mem_erase h')
    rw [erase_eq_of_notMem this] at h1
    exact (card_le_erase K u).trans (Nat.add_le_add_right h1 1)
  · rw [erase_eq_of_notMem hu] at h1
    exact (card_le_erase K w).trans (Nat.add_le_add_right h1 1)

theorem AtMost.branch {F G k u : ℕ} (l : Less F G u) (h0 : AtMost row G (k + 1))
    (h1 : AtMost row (G ^^^ (row (key u) &&& G)) k) : AtMost row F (k + 1) := fun K hK hF => by
  by_cases hu : u ∈ K
  · refine (card_le_erase K u).trans (Nat.add_le_add_right (h1 _ (hK.erase u) fun i hi => ?_) 1)
    rw [Nat.testBit_xor, Nat.testBit_and, hF.erase l i hi, hK u hu i (mem_of_mem_erase hi)]; rfl
  · have := h0 _ (hK.erase u) (hF.erase l)
    rwa [erase_eq_of_notMem hu] at this

/-- the lowest place of `q + 1` -/
theorem low (q : ℕ) : ∃ u, (q + 1).testBit u = true ∧ ((q + 1) ^^^ q) % 197 = key u ∧ Less (q + 1) ((q + 1) &&& q) u := by
  obtain ⟨u, h1, h2, h3⟩ := low_bit q
  exact ⟨u, h1, by rw [h2]; rfl, fun i hi h => h3 i hi h⟩

theorem greedy_sound : ∀ k F, greedy row k F = true → AtMost row F k := by
  intro k
  induction k with
  | zero =>
    intro F h
    cases F with
    | zero => exact atMost_zero _
    | succ q => exact absurd h (by simp [greedy])
  | succ k ih =>
    intro F h
    cases F with
    | zero => exact atMost_zero _
    | succ q =>
      change Nat.rec (motive := fun _ => Bool) (greedy row k ((q + 1) &&& q))
        (fun m _ => greedy row k (((q + 1) &&& q) ^^^ ((m + 1) ^^^ ((m + 1) &&& m))))
        (row (((q + 1) ^^^ q) % 197) &&& ((q + 1) &&& q)) = true at h
      obtain ⟨u, _, hu, l⟩ := low q
      rcases hN : row (((q + 1) ^^^ q) % 197) &&& ((q + 1) &&& q) with _ | m
      · rw [hN] at h; exact (ih _ h).single l
      · rw [hN] at h
        obtain ⟨w, hw, _, l'⟩ := low m
        refine AtMost.pair l (w := w) (fun i hi h' => ?_) ?_ (ih _ h)
        · rw [Nat.testBit_xor, h', Nat.testBit_xor]
          rcases h2 : (m + 1).testBit i with _ | _
          · rw [Nat.testBit_and, h2]; rfl
          · rw [l' i hi h2]; rfl
        · rw [← hN, Nat.testBit_and, hu] at hw
          exact (Bool.and_eq_true_iff.mp hw).1

theorem solve_sound {try' : ℕ → ℕ → Bool} : ∀ fuel F k, solve row try' fuel F k = true → AtMost row F k := by
  intro fuel
  induction fuel with
  | zero => intro F k h; exact absurd h (by simp [solve])
  | succ fuel ih =>
    intro F k h
    cases F with
    | zero => exact atMost_zero _
    | succ q =>
      change Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => Bool) false (fun j _ => solve row try' fuel (((q + 1) &&& q) ^^^
            (row (((q + 1) ^^^ q) % 197) &&& ((q + 1) &&& q))) j) k)
          (solve row try' fuel ((q + 1) &&& q) k)) true
        (Bool.rec (motive := fun _ => Bool) false (greedy row k (q + 1)) (try' (q + 1) k)) = true at h
      rcases h1 : greedy row k (q + 1) with _ | _
      · have h2 : Bool.rec (motive := fun _ => Bool) false (greedy row k (q + 1)) (try' (q + 1) k) = false := by
          rw [h1]; cases try' (q + 1) k <;> rfl
        rw [h2] at h
        rcases h3 : solve row try' fuel ((q + 1) &&& q) k with _ | _
        · rw [h3] at h; exact absurd h (by simp)
        · rw [h3] at h
          cases k with
          | zero => exact absurd h (by simp)
          | succ j =>
            obtain ⟨u, _, hu, l⟩ := low q
            exact AtMost.branch l (ih _ _ h3) (by rw [← hu]; exact ih _ _ h)
      · exact greedy_sound _ _ h1

theorem front_sound {stop : ℕ → ℕ → Bool} : ∀ d F k l, (∀ s ∈ front row stop d F k l, AtMost row s.1 s.2) →
    AtMost row F k ∧ ∀ s ∈ l, AtMost row s.1 s.2 := by
  intro d
  induction d with
  | zero => exact fun F k l h => ⟨h (F, k) (by simp [front]), fun s hs => h s (by simp [front, hs])⟩
  | succ d ih =>
    intro F k l h
    cases F with
    | zero => exact ⟨atMost_zero _, h⟩
    | succ q =>
      cases k with
      | zero => exact ⟨h (q + 1, 0) (by simp [front]), fun s hs => h s (by simp [front, hs])⟩
      | succ j =>
        rcases hs : stop (q + 1) (j + 1) with _ | _
        · simp only [front, hs, cond_false] at h
          obtain ⟨h1, h2⟩ := ih _ _ _ h
          obtain ⟨h3, h4⟩ := ih _ _ _ h2
          obtain ⟨u, _, hu, l'⟩ := low q
          exact ⟨AtMost.branch l' h3 (by rw [← hu]; exact h1), h4⟩
        · simp only [front, hs, cond_true] at h
          exact ⟨h (q + 1, j + 1) (by simp), fun s hs => h s (by simp [hs])⟩

/-- the whole search from its parts -/
theorem atMost_of_front {stop : ℕ → ℕ → Bool} {d F k : ℕ} (l : List (ℕ × ℕ)) (h : front row stop d F k [] = l)
    (hl : ∀ s ∈ l, AtMost row s.1 s.2) : AtMost row F k := (front_sound d F k [] (h ▸ hl)).1

/-- all states of a list -/
noncomputable def every (row : ℕ → ℕ) (try' : ℕ → ℕ → Bool) (fuel : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun s _ ih => Bool.rec (motive := fun _ => Bool) false ih (solve row try' fuel s.1 s.2)) l

theorem every_append {l m : List (ℕ × ℕ)} (h1 : ∀ s ∈ l, AtMost row s.1 s.2)
    (h2 : ∀ s ∈ m, AtMost row s.1 s.2) : ∀ s ∈ l ++ m, AtMost row s.1 s.2 := fun s hs =>
  (List.mem_append.mp hs).elim (h1 s) (h2 s)

theorem every_sound {try' : ℕ → ℕ → Bool} {fuel : ℕ} : ∀ l, every row try' fuel l = true →
    ∀ s ∈ l, AtMost row s.1 s.2 := by
  intro l
  induction l with
  | nil => exact fun _ s hs => absurd hs (by simp)
  | cons t l ih =>
    intro h s hs
    change Bool.rec (motive := fun _ => Bool) false (every row try' fuel l) (solve row try' fuel t.1 t.2) = true at h
    rcases h1 : solve row try' fuel t.1 t.2 with _ | _
    · rw [h1] at h; exact absurd h (by simp)
    · rw [h1] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact solve_sound _ _ _ h1
      · exact ih h s hs

/-- The independence number of a drawing, from the places `pos` of its points and the rows of the places. -/
theorem indepLe_of {n a F : ℕ} {D : Drawing n} (pos : Fin n → ℕ) (inv : ℕ → ℕ) (hinv : ∀ x, inv (pos x) = x.val)
    (hF : ∀ x, F.testBit (pos x) = true) (hrow : ∀ x y, (row (key (pos x))).testBit (pos y) = true → D.adj x y = true)
    (h : AtMost row F a) : D.IndepLe a := fun X hX => by
  have inj : Function.Injective pos := fun x y e => Fin.ext (by rw [← hinv x, ← hinv y, e])
  rw [← card_image_of_injective X inj]
  refine h _ (fun i hi j hj => ?_) fun i hi => ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    by_contra h'
    have := hrow x y (by simpa using h')
    rw [hX x hx y hy] at this
    exact absurd this (by simp)
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact hF x

end Row9.Plain
