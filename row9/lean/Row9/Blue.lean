/-
The blue side for any drawing with at most 192 points: if the base graph has no triangle and no bad pentagram and the
search with the trees of `Row9.Plan` has the value `true`, the thinned double lift has no blue nine-clique.
-/
module

public import Row9.TreeOK
public import Row9.Words
public import Row9.Relax

set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

/-- No pentagram `a < b < c < d < e` with the edges `ac`, `ad`, `bd`, `be`, `ce`. -/
def _root_.Row9.Drawing.PentaFree {n : ℕ} (D : Drawing n) : Prop :=
  ∀ a b c d e, a < b → b < c → c < d → d < e → D.adj a c = true → D.adj a d = true → D.adj b d = true →
    D.adj b e = true → D.adj c e = true → False

/-! ### The pentagram test, with the same engine -/

section
variable {n A : ℕ} {full : ℕ} {chk : ℕ → ℕ → ℕ → Bool} {R : ℕ → ℕ}

theorem meet_step {T : Tree} {k E D v : ℕ} (h : run R full chk (.meet k T) E D = true) (hD : D.testBit v = true)
    (hE : E.testBit (k + v) = true) : ∃ D', D'.testBit v = true ∧ run R full chk T E D' = true := by
  have hD' : (D &&& (E >>> k)).testBit v = true := by rw [Nat.testBit_and, hD, Nat.testBit_shiftRight, hE]; rfl
  change Nat.rec (motive := fun _ => Bool) true (fun m _ => run R full chk T E (Nat.succ m)) (D &&& (E >>> k)) = true at h
  rcases he : D &&& (E >>> k) with _ | m
  · rw [he] at hD'; simp at hD'
  · rw [he] at h hD'
    exact ⟨m+1, hD', h⟩

theorem pick_step {T : Tree} {E D v : ℕ} (h : run R full chk (.pick T) E D = true) (hD : D.testBit v = true) :
    run R full chk T (2 ^ 576 * E + R (pos v)) full = true := by
  replace h : loop R full (run R full chk T) E 200 D = true := h
  exact loop_sound 200 D h v hD

end

/-- the places are filled in the order `a`, `c`, `d`, `b`, `e` -/
def pentaTree : Tree :=
  .pick (.meet 0 (.meet 192 (.pick (.meet 576 (.meet 192 (.pick (.meet 0 (.meet 1344 (.meet 960 (.pick
    (.meet 0 (.meet 1152 (.meet 768 (.pick (.leaf 0 0 0)))))))))))))))

theorem pentaFree_of {n A : ℕ} (D : Drawing n) (hn : n ≤ 192)
    (hadj : ∀ x y, D.adj x y = (bitRow n A x).testBit y)
    (h : run (fun r => recd n A (vtx r)) (2 ^ n - 1) (fun _ _ _ => false) pentaTree 0 (2 ^ n - 1) = true) :
    D.PentaFree := by
  intro a b c d e ab bc cd de ac ad bd be ce
  have full : ∀ x : Fin n, (2 ^ n - 1).testBit x.val = true := fun x => by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true x.isLt
  have l : ∀ x : Fin n, x.val < 192 := fun x => by have := x.isLt; omega
  have ab : a.val < b.val := ab
  have bc : b.val < c.val := bc
  have cd : c.val < d.val := cd
  have de : d.val < e.val := de
  let ys : ℕ → ℕ := fun i => [a.val, c.val, d.val, b.val].getD i 0
  have hy : ∀ i < 4, ys i < 192 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact l a
    · exact l c
    · exact l d
    · exact l b
  have adjb : ∀ x y : Fin n, D.adj x y = true → (recd n A x).testBit y = true := fun x y h => by
    rw [recd_adj (l y), ← hadj]; exact h
  have sy : ∀ x y, D.adj x y = true → D.adj y x = true := fun x y h => by rw [D.adj_symm]; exact h
  have e1 : ∀ i < 1, ∀ b < 576, _ := env_bit (A := A) (ys := ys) hn 1 (fun i hi => hy i (by omega))
  have e2 : ∀ i < 2, ∀ b < 576, _ := env_bit (A := A) (ys := ys) hn 2 (fun i hi => hy i (by omega))
  have e3 : ∀ i < 3, ∀ b < 576, _ := env_bit (A := A) (ys := ys) hn 3 (fun i hi => hy i (by omega))
  have e4 : ∀ i < 4, ∀ b < 576, _ := env_bit (A := A) (ys := ys) hn 4 (fun i hi => hy i (by omega))
  have pk : ∀ {T : Tree} {m S : ℕ} (v : Fin n), ys m = v.val → S.testBit v.val = true →
      run (fun r => recd n A (vtx r)) (2 ^ n - 1) (fun _ _ _ => false) (.pick T) (env n A ys m) S = true →
      run (fun r => recd n A (vtx r)) (2 ^ n - 1) (fun _ _ _ => false) T (env n A ys (m+1)) (2 ^ n - 1) = true := by
    intro T m S v hv hS h
    have := pick_step h hS
    rw [vtx_pos _ (l v)] at this
    rw [env, hv]; exact this
  have h := pk (m := 0) a rfl (full a) h
  obtain ⟨S, hS, h⟩ := meet_step h (full c) (by
    have := e1 0 (by decide) c.val (by have := l c; omega)
    rw [show 576 * 0 + c.val = 0 + c.val by omega] at this
    rw [this]; exact adjb a c ac)
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e1 0 (by decide) (192 + c.val) (by have := l c; omega)
    rw [show 576 * 0 + (192 + c.val) = 192 + c.val by omega] at this
    rw [this, recd_ge hn (l c)]; exact decide_eq_true (show a.val ≤ c.val by omega))
  have h := pk (m := 1) c rfl hS h
  obtain ⟨S, hS, h⟩ := meet_step h (full d) (by
    have := e2 1 (by decide) d.val (by have := l d; omega)
    rw [show 576 * 1 + d.val = 576 + d.val by omega] at this
    rw [this]; exact adjb a d ad)
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e2 0 (by decide) (192 + d.val) (by have := l d; omega)
    rw [show 576 * 0 + (192 + d.val) = 192 + d.val by omega] at this
    rw [this, recd_ge hn (l d)]; exact decide_eq_true (show c.val ≤ d.val by omega))
  have h := pk (m := 2) d rfl hS h
  obtain ⟨S, hS, h⟩ := meet_step h (full b) (by
    have := e3 0 (by decide) b.val (by have := l b; omega)
    rw [show 576 * 0 + b.val = 0 + b.val by omega] at this
    rw [this]; exact adjb d b (sy _ _ bd))
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e3 2 (by decide) (192 + b.val) (by have := l b; omega)
    rw [show 576 * 2 + (192 + b.val) = 1344 + b.val by omega] at this
    rw [this, recd_ge hn (l b)]; exact decide_eq_true (show a.val ≤ b.val by omega))
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e3 1 (by decide) (384 + b.val) (by have := l b; omega)
    rw [show 576 * 1 + (384 + b.val) = 960 + b.val by omega] at this
    rw [this, recd_le hn (l b)]; exact decide_eq_true (show b.val ≤ c.val by omega))
  have h := pk (m := 3) b rfl hS h
  obtain ⟨S, hS, h⟩ := meet_step h (full e) (by
    have := e4 0 (by decide) e.val (by have := l e; omega)
    rw [show 576 * 0 + e.val = 0 + e.val by omega] at this
    rw [this]; exact adjb b e be)
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e4 2 (by decide) e.val (by have := l e; omega)
    rw [show 576 * 2 + e.val = 1152 + e.val by omega] at this
    rw [this]; exact adjb c e ce)
  obtain ⟨S, hS, h⟩ := meet_step h hS (by
    have := e4 1 (by decide) (192 + e.val) (by have := l e; omega)
    rw [show 576 * 1 + (192 + e.val) = 768 + e.val by omega] at this
    rw [this, recd_ge hn (l e)]; exact decide_eq_true (show d.val ≤ e.val by omega))
  have := pick_step h hS
  exact absurd this (by simp [run])

/-! ### Labels as numbers -/

/-- the label `a` relative to the label `o`, as a number below 9 -/
def lab (o a : Rl) : ℕ := 3 * (a.1 - o.1).val + (a.2 - o.2).val

theorem lab_facts : ∀ o a b : Rl, lab o a < 9 ∧ up1 (lab o a) (lab o b) = decide (b.1 = a.1 + 1) ∧
    up2 (lab o a) (lab o b) = decide (b.2 = a.2 + 1) := by decide +kernel

theorem exch_facts : ∀ p < 9, ∀ q < 9, up1 (exch p) (exch q) = up2 p q ∧ up2 (exch p) (exch q) = up1 p q := by
  decide +kernel

/-! ### The theorem -/

/-- a statement for every point, from statements for sets of points that contain all of them -/
theorem of_blocks {n : ℕ} {P : ℕ → Prop} (B : List ℕ) (c : ∀ v < n, ∃ S ∈ B, S.testBit v = true) (h : ∀ S ∈ B, P S) :
    ∀ v < n, ∃ S, S.testBit v = true ∧ P S := fun v hv => by
  obtain ⟨S, h1, h2⟩ := c v hv
  exact ⟨S, h2, h S h1⟩

theorem cliqueFree_of_search {n A : ℕ} {th : ℕ → ℕ → Bool} (D : Drawing n) (hn : n ≤ 192)
    (hadj : ∀ x y, D.adj x y = (bitRow n A x).testBit y)
    (hthin : ∀ x y, D.thin x y = th x y) (tri : D.TriFree) (penta : D.PentaFree)
    (hr : ∀ T ∈ parts, ∀ v < n, ∃ S, S.testBit v = true ∧
      run (fun r => recd n A (vtx r)) (2 ^ n - 1) (chk th) T 0 S = true) :
    (lift D).CliqueFree 9 := by
  intro K hK
  obtain ⟨x, r, h1, h2⟩ := relaxed D K hK
  -- places as numbers
  let y : ℕ → Fin n := fun j => if h : j < 9 then x ⟨j, h⟩ else x 0
  let a : ℕ → Rl := fun j => if h : j < 9 then r ⟨j, h⟩ else r 0
  have hy : ∀ j (h : j < 9), y j = x ⟨j, h⟩ := fun j h => by simp only [y, dif_pos h]
  have ha : ∀ j (h : j < 9), a j = r ⟨j, h⟩ := fun j h => by simp only [a, dif_pos h]
  have mono : ∀ j k, j < k → k < 9 → y j ≤ y k := fun j k h hk => by
    rw [hy j (by omega), hy k hk]; exact (h1 _ _ (by exact h)).1
  let b : ℕ → ℕ := fun j => lab (r 0) (a j)
  have hb : ∀ j, b j < 9 := fun j => (lab_facts (r 0) (a j) (a j)).1
  have hb1 : ∀ j k, up1 (b j) (b k) = decide ((a k).1 = (a j).1 + 1) := fun j k => (lab_facts (r 0) (a j) (a k)).2.1
  have hb2 : ∀ j k, up2 (b j) (b k) = decide ((a k).2 = (a j).2 + 1) := fun j k => (lab_facts (r 0) (a j) (a k)).2.2
  have ed : ∀ j k, j < k → k < 9 → Ed b j k → D.adj (y j) (y k) = true := fun j k h hk e => by
    obtain ⟨e1, e2⟩ := e
    rw [hb1, decide_eq_false_iff_not] at e1
    rw [hb2, decide_eq_false_iff_not] at e2
    have := (h1 ⟨j, by omega⟩ ⟨k, hk⟩ (by exact h)).2
    rw [← hy j (by omega), ← hy k hk, ← ha j (by omega), ← ha k hk] at this
    rcases this with h3 | h3 | h3
    · exact h3
    · exact (e1 h3).elim
    · exact (e2 h3).elim
  have clean : Clean b := by
    refine ⟨fun j _ => hb j, fun p q s pq qs s9 e1 e2 e3 => ?_, fun p q s t u pq qs st tu u9 e1 e2 e3 e4 e5 => ?_⟩
    · exact tri _ _ _ (ed p q pq (by omega) e1) (ed q s qs s9 e3) (ed p s (by omega) s9 e2)
    · have e1 := ed p s (by omega) (by omega) e1
      have e2 := ed p t (by omega) (by omega) e2
      have e3 := ed q t (by omega) (by omega) e3
      have e4 := ed q u (by omega) u9 e4
      have e5 := ed s u (by omega) u9 e5
      rcases (mono p q pq (by omega)).lt_or_eq with f1 | f1
      · rcases (mono q s qs (by omega)).lt_or_eq with f2 | f2
        · rcases (mono s t st (by omega)).lt_or_eq with f3 | f3
          · rcases (mono t u tu u9).lt_or_eq with f4 | f4
            · exact penta _ _ _ _ _ f1 f2 f3 f4 e1 e2 e3 e4 e5
            · rw [f4] at e2; exact tri _ _ _ e1 e5 e2
          · rw [← f3] at e3; exact tri _ _ _ e3 e5 e4
        · rw [← f2] at e1; exact tri _ _ _ e1 e3 e2
      · rw [← f1] at e4; exact tri _ _ _ e1 e5 e4
  have b0 : b 0 = 0 := by
    have : a 0 = r 0 := ha 0 (by decide)
    simp only [b, this, lab, sub_self]; rfl
  obtain ⟨w, hw, hdig⟩ := word_mem clean b0
  have hE : Emb n A w fun j => (y j).val := by
    refine ⟨fun j _ => (y j).isLt, mono, fun j k h hk u1 u2 => ?_⟩
    have e : Ed b j k := by
      rcases hdig with hd | hd
      · rw [hd j (by omega), hd k hk] at u1 u2; exact ⟨u1, u2⟩
      · rw [hd j (by omega), hd k hk] at u1 u2
        rw [(exch_facts _ (hb j) _ (hb k)).1] at u1
        rw [(exch_facts _ (hb j) _ (hb k)).2] at u2
        exact ⟨u2, u1⟩
    have := ed j k h hk e
    exact ⟨by rw [← hadj]; exact this, by rw [← hadj, D.adj_symm]; exact this⟩
  obtain ⟨T, hT, hm⟩ := parts_words hw
  obtain ⟨rr, E, hchk, hbits⟩ := search_sound hn hE (parts_stat T hT) hm (hr T hT)
  obtain ⟨strict, con1, con2, j0, k0, hjk, hk9, u1, u2, nadj, col⟩ := chk_sound hn hE.lt hbits hchk
  have str : ∀ m j, j + m < 8 → y j < y (j + m + 1) := by
    intro m
    induction m with
    | zero => intro j h; exact strict j h
    | succ m ih => intro j h; exact lt_trans (ih j (by omega)) (strict (j + m + 1) (by omega))
  obtain ⟨p, hp1, hp2⟩ := h2 fun j k h => by
    have := str (k.val - j.val - 1) j.val (by have := k.isLt; have : j.val < k.val := h; omega)
    have h : j.val < k.val := h
    rw [show j.val + (k.val - j.val - 1) + 1 = k.val by omega, hy _ j.isLt, hy _ k.isLt] at this
    exact this
  let q : ℕ → Two := fun j => if h : j < 9 then p ⟨j, h⟩ else p 0
  have hq : ∀ j (h : j < 9), q j = p ⟨j, h⟩ := fun j h => by simp only [q, dif_pos h]
  have hqa : ∀ j, j < 9 → (q j).1.2 = (a j).1 ∧ (q j).2.2 = (a j).2 := fun j h => by
    rw [hq j h, ha j h, ← hp1]; exact ⟨rfl, rfl⟩
  have blue : ∀ j k, j < k → k < 9 → (bitRow n A (y j)).testBit (y k) = false →
      (Up (q j).1 (q k).1 ∧ ¬ Up (q j).2 (q k).2) ∨ (¬ Up (q j).1 (q k).1 ∧ Up (q j).2 (q k).2) ∨
      (Up (q j).1 (q k).1 ∧ Up (q j).2 (q k).2 ∧ D.thin (y j) (y k) = false) := fun j k h hk na => by
    have := hp2 ⟨j, by omega⟩ ⟨k, hk⟩ (by exact h)
    rw [← hy j (by omega), ← hy k hk, ← hq j (by omega), ← hq k hk] at this
    rcases this with h3 | h3
    · rw [hadj, na] at h3; simp at h3
    · exact h3
  have f1 : ∀ j k, j < k → k < 9 → up1 (b j) (b k) = true → up2 (b j) (b k) = false →
      (bitRow n A (y j)).testBit (y k) = false → (q j).1.1 = (q k).1.1 := fun j k h hk v1 v2 na => by
    rw [hb2, decide_eq_false_iff_not, ← (hqa j (by omega)).2, ← (hqa k hk).2] at v2
    rcases blue j k h hk na with h3 | h3 | h3
    · exact h3.1.1
    · exact (v2 h3.2.2).elim
    · exact h3.1.1
  have f2 : ∀ j k, j < k → k < 9 → up1 (b j) (b k) = false → up2 (b j) (b k) = true →
      (bitRow n A (y j)).testBit (y k) = false → (q j).2.1 = (q k).2.1 := fun j k h hk v1 v2 na => by
    rw [hb1, decide_eq_false_iff_not, ← (hqa j (by omega)).1, ← (hqa k hk).1] at v1
    rcases blue j k h hk na with h3 | h3 | h3
    · exact (v1 h3.1.2).elim
    · exact h3.2.1
    · exact h3.2.1.1
  have f3 : up1 (b j0) (b k0) = true → up2 (b j0) (b k0) = true → (q j0).1.1 = (q k0).1.1 →
      (q j0).2.1 = (q k0).2.1 → False := fun v1 v2 s1 s2 => by
    rw [hb1, decide_eq_true_eq, ← (hqa j0 (by omega)).1, ← (hqa k0 hk9).1] at v1
    rw [hb2, decide_eq_true_eq, ← (hqa j0 (by omega)).2, ← (hqa k0 hk9).2] at v2
    have t : D.thin (y j0) (y k0) = true := by rw [hthin]; exact col
    rcases blue j0 k0 hjk hk9 nadj with h3 | h3 | h3
    · exact h3.2 ⟨s2, v2⟩
    · exact h3.1 ⟨s1, v1⟩
    · rw [t] at h3; exact absurd h3.2.2 (by simp)
  rcases hdig with hd | hd
  · have c1 := con1 (fun j => (q j).1.1) fun j k h hk v1 v2 na => by
      rw [hd j (by omega), hd k hk] at v1 v2; exact f1 j k h hk v1 v2 na
    have c2 := con2 (fun j => (q j).2.1) fun j k h hk v1 v2 na => by
      rw [hd j (by omega), hd k hk] at v1 v2; exact f2 j k h hk v1 v2 na
    rw [hd j0 (by omega), hd k0 hk9] at u1 u2
    exact f3 u1 u2 ((c1 j0 (by omega)).trans (c1 k0 hk9).symm) ((c2 j0 (by omega)).trans (c2 k0 hk9).symm)
  · have c1 := con1 (fun j => (q j).2.1) fun j k h hk v1 v2 na => by
      rw [hd j (by omega), hd k hk] at v1 v2
      rw [(exch_facts _ (hb j) _ (hb k)).1] at v1
      rw [(exch_facts _ (hb j) _ (hb k)).2] at v2
      exact f2 j k h hk v2 v1 na
    have c2 := con2 (fun j => (q j).1.1) fun j k h hk v1 v2 na => by
      rw [hd j (by omega), hd k hk] at v1 v2
      rw [(exch_facts _ (hb j) _ (hb k)).1] at v1
      rw [(exch_facts _ (hb j) _ (hb k)).2] at v2
      exact f1 j k h hk v2 v1 na
    rw [hd j0 (by omega), hd k0 hk9] at u1 u2
    rw [(exch_facts _ (hb j0) _ (hb k0)).1] at u1
    rw [(exch_facts _ (hb j0) _ (hb k0)).2] at u2
    exact f3 u2 u1 ((c2 j0 (by omega)).trans (c2 k0 hk9).symm) ((c1 j0 (by omega)).trans (c1 k0 hk9).symm)

end Row9.Blue
