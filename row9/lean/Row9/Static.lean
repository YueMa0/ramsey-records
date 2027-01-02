/-
The search tree serves a word if it has a leaf for it and if everything that is asked for on the way to this leaf
follows from the forced graph of the word and from the order of the places.  `stat` checks this for all leaves, without
any drawing.  `run_sound`: if the search with such a tree has the value `true`, every placement of a word of the tree
has passed the check `chk`.
-/
module

public import Row9.Check

set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

/-- What is asked for in `meet k` when `d` points are placed follows for the leaf with the word `w` and the places `t`:
the new point has the place `dig t d`, the older one the place `dig t (d-1-k/576)`. -/
def implied (w t d k : ℕ) : Bool :=
  Nat.blt d 9 && Nat.blt (Nat.div k 576) d && Nat.beq (Nat.mod k 192) 0 &&
    (fun a b => match Nat.div (Nat.mod k 576) 192 with
      | 0 => (Nat.blt a b && !(up1 (dig w a) (dig w b)) && !(up2 (dig w a) (dig w b))) ||
          (Nat.blt b a && !(up1 (dig w b) (dig w a)) && !(up2 (dig w b) (dig w a)))
      | 1 => Nat.blt b a
      | _ => Nat.blt a b) (dig t d) (dig t (d - 1 - Nat.div k 576))

noncomputable def allC (P : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => Bool.rec (motive := fun _ => Bool) false ih (P c)) l

noncomputable def stat (T : Tree) : List (ℕ × ℕ) → ℕ → Bool :=
  Tree.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → Bool)
    (fun w t r H d => Nat.beq d 9 && allOf (fun i => Nat.blt (dig t i) 9) places &&
      allOf (fun j => Nat.ble (dig r j) 8 && Nat.beq (dig t (8 - dig r j)) j) places &&
      allC (fun c => implied w t c.1 c.2) H)
    (fun _ _ iha ihb H d => Bool.rec (motive := fun _ => Bool) false (ihb H d) (iha H d))
    (fun k _ ih H d => ih ((d, k) :: H) d)
    (fun _ ih H d => ih H (Nat.succ d)) T

/-- the leaf `w t r` occurs in the tree -/
def Mem (w t r : ℕ) : Tree → Prop
  | .leaf w' t' r' => w = w' ∧ t = t' ∧ r = r'
  | .both a b => Mem w t r a ∨ Mem w t r b
  | .meet _ a => Mem w t r a
  | .pick a => Mem w t r a

/-- the words of the leaves, in front of `L` -/
noncomputable def leafWords (T : Tree) : List ℕ → List ℕ :=
  Tree.rec (motive := fun _ => List ℕ → List ℕ) (fun w _ _ L => w :: L) (fun _ _ iha ihb L => iha (ihb L))
    (fun _ _ ih L => ih L) (fun _ ih L => ih L) T

theorem allC_eq {P : ℕ × ℕ → Bool} : ∀ {l : List (ℕ × ℕ)}, allC P l = true → ∀ c ∈ l, P c = true := by
  intro l
  induction l with
  | nil => intro _ j h; simp at h
  | cons i l ih =>
    intro h j hj
    obtain ⟨h1, h2⟩ := and_true_of (a := P i) (b := allC P l) h
    rcases List.mem_cons.mp hj with e | e
    · rw [e]; exact h1
    · exact ih h2 j e

theorem leafWords_mem (w : ℕ) : ∀ (T : Tree) (L : List ℕ), w ∈ leafWords T L → w ∈ L ∨ ∃ t r, Mem w t r T := by
  intro T
  induction T with
  | leaf w' t r =>
    intro L h
    rcases List.mem_cons.mp h with h | h
    · exact Or.inr ⟨t, r, h, rfl, rfl⟩
    · exact Or.inl h
  | both a b iha ihb =>
    intro L h
    rcases iha _ h with h | ⟨t, r, h⟩
    · rcases ihb _ h with h | ⟨t, r, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, r, Or.inr h⟩
    · exact Or.inr ⟨t, r, Or.inl h⟩
  | meet k a ih => exact fun L h => ih L h
  | pick a ih => exact fun L h => ih L h

theorem stat_hist {w t r : ℕ} : ∀ (T : Tree) (H : List (ℕ × ℕ)) (d : ℕ), stat T H d = true → Mem w t r T →
    d ≤ 9 ∧ ∀ c ∈ H, implied w t c.1 c.2 = true := by
  intro T
  induction T with
  | leaf w' t' r' =>
    rintro H d h ⟨rfl, rfl, rfl⟩
    change (Nat.beq d 9 && allOf (fun i => Nat.blt (dig t i) 9) places &&
      allOf (fun j => Nat.ble (dig r j) 8 && Nat.beq (dig t (8 - dig r j)) j) places &&
      allC (fun c => implied w t c.1 c.2) H) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨(Nat.eq_of_beq_eq_true h.1.1.1).le, allC_eq h.2⟩
  | both a b iha ihb =>
    intro H d h hm
    obtain ⟨h1, h2⟩ := and_true_of (a := stat a H d) (b := stat b H d) h
    exact hm.elim (iha H d h1) (ihb H d h2)
  | meet k a ih =>
    intro H d h hm
    obtain ⟨h1, h2⟩ := ih ((d, k) :: H) d h hm
    exact ⟨h1, fun c hc => h2 c (List.mem_cons_of_mem _ hc)⟩
  | pick a ih =>
    intro H d h hm
    obtain ⟨h1, h2⟩ := ih H (d+1) h hm
    exact ⟨by omega, h2⟩

/-- A placement of the word `w` in the drawing with the matrix `A`: weakly increasing, and the pairs of places that go
up in neither index are joined. -/
structure Emb (n A w : ℕ) (x : ℕ → ℕ) : Prop where
  lt : ∀ j < 9, x j < n
  mono : ∀ j k, j < k → k < 9 → x j ≤ x k
  edge : ∀ j k, j < k → k < 9 → up1 (dig w j) (dig w k) = false → up2 (dig w j) (dig w k) = false →
    (bitRow n A (x j)).testBit (x k) = true ∧ (bitRow n A (x k)).testBit (x j) = true

section
variable {n A w t r : ℕ} {x : ℕ → ℕ} (hn : n ≤ 192) (hx : Emb n A w x)
include hn hx

/-- what is asked for in `meet k` is true -/
theorem implied_sound (ht : ∀ i < 9, dig t i < 9) {d k : ℕ} (h : implied w t d k = true) :
    (env n A (fun i => x (dig t i)) d).testBit (k + x (dig t d)) = true := by
  simp only [implied, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 : d < 9 := Nat.le_of_ble_eq_true h1
  have h2 : k / 576 < d := Nat.le_of_ble_eq_true h2
  have h3 : k % 192 = 0 := Nat.eq_of_beq_eq_true h3
  have hd := hx.lt _ (ht d h1)
  have hi := ht (d - 1 - k / 576) (by omega)
  have big : ∀ i < d, x (dig t i) < 192 := fun i hi => lt_of_lt_of_le (hx.lt _ (ht i (by omega))) hn
  have hm : k % 576 / 192 = 0 ∨ k % 576 / 192 = 1 ∨ k % 576 / 192 = 2 := by omega
  have e : k + x (dig t d) = 576 * (k / 576) + (192 * (k % 576 / 192) + x (dig t d)) := by omega
  rw [e, env_bit hn d big _ h2 _ (by omega)]
  change (match k % 576 / 192 with
      | 0 => (Nat.blt (dig t d) (dig t (d - 1 - k / 576)) && !(up1 (dig w (dig t d)) (dig w (dig t (d - 1 - k / 576)))) &&
            !(up2 (dig w (dig t d)) (dig w (dig t (d - 1 - k / 576))))) ||
          (Nat.blt (dig t (d - 1 - k / 576)) (dig t d) && !(up1 (dig w (dig t (d - 1 - k / 576))) (dig w (dig t d))) &&
            !(up2 (dig w (dig t (d - 1 - k / 576))) (dig w (dig t d))))
      | 1 => Nat.blt (dig t (d - 1 - k / 576)) (dig t d)
      | _ => Nat.blt (dig t d) (dig t (d - 1 - k / 576))) = true at h4
  rcases hm with hm | hm | hm
  · rw [hm] at h4 ⊢
    rw [show 192 * 0 + x (dig t d) = x (dig t d) by omega, recd_adj (by omega)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h4
    rcases h4 with ⟨⟨h5, h6⟩, h7⟩ | ⟨⟨h5, h6⟩, h7⟩
    · exact (hx.edge _ _ (Nat.le_of_ble_eq_true h5) hi h6 h7).2
    · exact (hx.edge _ _ (Nat.le_of_ble_eq_true h5) (ht d h1) h6 h7).1
  · rw [hm] at h4 ⊢
    rw [show 192 * 1 + x (dig t d) = 192 + x (dig t d) by omega, recd_ge hn (by omega)]
    exact decide_eq_true (hx.mono _ _ (Nat.le_of_ble_eq_true h4) (ht d h1))
  · rw [hm] at h4 ⊢
    rw [show 192 * 2 + x (dig t d) = 384 + x (dig t d) by omega, recd_le hn (by omega)]
    exact decide_eq_true (hx.mono _ _ (Nat.le_of_ble_eq_true h4) hi)

theorem run_sound {chk : ℕ → ℕ → ℕ → Bool} (ht : ∀ i < 9, dig t i < 9) :
    ∀ (T : Tree) (H : List (ℕ × ℕ)) (d D : ℕ), stat T H d = true → Mem w t r T →
      (d < 9 → D.testBit (x (dig t d)) = true) →
      run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk T (env n A (fun i => x (dig t i)) d) D = true →
      chk w r (env n A (fun i => x (dig t i)) 9) = true := by
  intro T
  induction T with
  | leaf w' t' r' =>
    rintro H d D h ⟨rfl, rfl, rfl⟩ _ hr
    have h : (Nat.beq d 9 && allOf (fun i => Nat.blt (dig t i) 9) places &&
      allOf (fun j => Nat.ble (dig r j) 8 && Nat.beq (dig t (8 - dig r j)) j) places &&
      allC (fun c => implied w t c.1 c.2) H) = true := h
    simp only [Bool.and_eq_true] at h
    have hd : d = 9 := Nat.eq_of_beq_eq_true h.1.1.1
    subst hd
    exact hr
  | both a b iha ihb =>
    intro H d D h hm hD hr
    obtain ⟨h1, h2⟩ := and_true_of (a := stat a H d) (b := stat b H d) h
    obtain ⟨r1, r2⟩ := and_true_of (a := run _ _ chk a _ D) (b := run _ _ chk b _ D) hr
    exact hm.elim (fun hm => iha H d D h1 hm hD r1) (fun hm => ihb H d D h2 hm hD r2)
  | meet k a ih =>
    intro H d D h hm hD hr
    have hi := (stat_hist a ((d, k) :: H) d h hm).2 (d, k) List.mem_cons_self
    have hb := implied_sound hn hx ht hi
    have hd : d < 9 := by
      simp only [implied, Bool.and_eq_true] at hi
      exact Nat.le_of_ble_eq_true hi.1.1.1
    have hD' : (D &&& (env n A (fun i => x (dig t i)) d >>> k)).testBit (x (dig t d)) = true := by
      rw [Nat.testBit_and, hD hd, Nat.testBit_shiftRight, hb]; rfl
    change Nat.rec (motive := fun _ => Bool) true (fun m _ => run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk a
      (env n A (fun i => x (dig t i)) d) (Nat.succ m)) (D &&& (env n A (fun i => x (dig t i)) d >>> k)) = true at hr
    rcases he : D &&& (env n A (fun i => x (dig t i)) d >>> k) with _ | m
    · rw [he] at hD'; simp at hD'
    · rw [he] at hr hD'
      exact ih ((d, k) :: H) d (m+1) h hm (fun _ => hD') hr
  | pick a ih =>
    intro H d D h hm hD hr
    have hd := (stat_hist a H (d+1) h hm).1
    have hv := hx.lt _ (ht d (by omega))
    replace hr : loop (fun r => recd n A (vtx r)) (2 ^ n - 1) (run (fun r => recd n A (vtx r)) (2 ^ n - 1) chk a)
      (env n A (fun i => x (dig t i)) d) 200 D = true := hr
    have := loop_sound 200 D hr _ (hD (by omega))
    rw [vtx_pos _ (by omega)] at this
    refine ih H (d+1) (2 ^ n - 1) h hm (fun h9 => ?_) this
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (hx.lt _ (ht _ h9))

end

theorem leaf_ok {w t r : ℕ} : ∀ (T : Tree) (H : List (ℕ × ℕ)) (d : ℕ), stat T H d = true → Mem w t r T →
    (∀ i < 9, dig t i < 9) ∧ ∀ j < 9, dig r j ≤ 8 ∧ dig t (8 - dig r j) = j := by
  have mem : ∀ i < 9, i ∈ places := by decide
  intro T
  induction T with
  | leaf w' t' r' =>
    rintro H d h ⟨rfl, rfl, rfl⟩
    have h : (Nat.beq d 9 && allOf (fun i => Nat.blt (dig t i) 9) places &&
      allOf (fun j => Nat.ble (dig r j) 8 && Nat.beq (dig t (8 - dig r j)) j) places &&
      allC (fun c => implied w t c.1 c.2) H) = true := h
    simp only [Bool.and_eq_true] at h
    refine ⟨fun i hi => Nat.le_of_ble_eq_true (allOf_eq h.1.1.2 i (mem i hi)), fun j hj => ?_⟩
    have := allOf_eq h.1.2 j (mem j hj)
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩
  | both a b iha ihb =>
    intro H d h hm
    obtain ⟨h1, h2⟩ := and_true_of (a := stat a H d) (b := stat b H d) h
    exact hm.elim (iha H d h1) (ihb H d h2)
  | meet k a ih => exact fun H d h hm => ih ((d, k) :: H) d h hm
  | pick a ih => exact fun H d h hm => ih H (d+1) h hm

/-- If a search with a correct tree has the value `true`, every placement of a word of the tree passes the check. -/
theorem search_sound {n A w : ℕ} {th : ℕ → ℕ → Bool} {x : ℕ → ℕ} {T : Tree} (hn : n ≤ 192) (hx : Emb n A w x)
    (hs : stat T [] 0 = true) (hm : ∃ t r, Mem w t r T)
    (hr : ∀ v < n, ∃ D, D.testBit v = true ∧ run (fun r => recd n A (vtx r)) (2 ^ n - 1) (chk th) T 0 D = true) :
    ∃ r E, chk th w r E = true ∧
      ∀ j < 9, ∀ b < 576, E.testBit (576 * dig r j + b) = (recd n A (x j)).testBit b := by
  obtain ⟨t, r, hm⟩ := hm
  obtain ⟨ht, hp⟩ := leaf_ok T [] 0 hs hm
  obtain ⟨D, hD, hr⟩ := hr (x (dig t 0)) (hx.lt _ (ht 0 (by decide)))
  refine ⟨r, _, run_sound hn hx ht T [] 0 D hs hm (fun _ => hD) hr, fun j hj b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp j hj
  rw [env_bit hn 9 (fun i hi => lt_of_lt_of_le (hx.lt _ (ht i hi)) hn) _ (by omega) b hb]
  rw [show 9 - 1 - dig r j = 8 - dig r j by omega, h2]

end Row9.Blue
