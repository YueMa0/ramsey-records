/-
The un-doubling lemma.  A relaxed label forgets the sides: `((s,i),(t,c))` becomes `(i,c)`.  Every blue clique `F` inside
one fibre gets a list of `F.card` relaxed labels that behave like the labels of points over different base points: each
goes up in one index from every earlier one, and if every point of `F` goes up to every point of a later fibre `G` (in the
full sense), then every label of `F` goes up to every label of `G`.  So a blue nine-clique gives nine base points in
weakly increasing order and nine relaxed labels; if the base points are different, these are the labels of the clique.
-/
module

public import Row9.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Row9.Blue

abbrev Rl := Fin 3 × Fin 3

def rel (p : Two) : Rl := (p.1.2, p.2.2)

/-- matched in the full sense: one of the two levels goes up -/
def Mt (p q : Two) : Prop := Up p.1 q.1 ∨ Up p.2 q.2

/-- matched in the relaxed sense: one of the two indices goes up -/
def Mr (a b : Rl) : Prop := b.1 = a.1 + 1 ∨ b.2 = a.2 + 1

instance : DecidableRel Mr := fun a b => inferInstanceAs (Decidable (b.1 = a.1 + 1 ∨ b.2 = a.2 + 1))

/-! ### Finite facts on labels -/

theorem Mt.mr {p q : Two} (h : Mt p q) : Mr (rel p) (rel q) := h.imp And.right And.right

theorem up_first (p q1 q2 : Two) (h1 : q1.1 = q2.1) (h2 : q1.2.1 ≠ q2.2.1) (h3 : Mt p q1) (h4 : Mt p q2) :
    q1.1.2 = p.1.2 + 1 := by
  simp only [Mt, Up] at *; grind

theorem up_first' (q p1 p2 : Two) (h1 : p1.1 = p2.1) (h2 : p1.2.1 ≠ p2.2.1) (h3 : Mt p1 q) (h4 : Mt p2 q) :
    q.1.2 = p1.1.2 + 1 := by
  simp only [Mt, Up] at *; grind

theorem up_second (p q1 q2 : Two) (h1 : q1.1.1 ≠ q2.1.1) (h2 : q1.2.2 = q2.2.2) (h3 : Mt p q1) (h4 : Mt p q2) :
    q1.2.2 = p.2.2 + 1 := by
  simp only [Mt, Up] at *; grind

theorem up_second' (q p1 p2 : Two) (h1 : p1.1.1 ≠ p2.1.1) (h2 : p1.2.2 = p2.2.2) (h3 : Mt p1 q) (h4 : Mt p2 q) :
    q.2.2 = p1.2.2 + 1 := by
  simp only [Mt, Up] at *; grind

theorem no_mix (p1 p2 q1 q2 : Two) (h1 : p1.1 = p2.1) (h2 : p1.2.1 ≠ p2.2.1) (h3 : q1.1.1 ≠ q2.1.1) (a : Mt p1 q1)
    (b : Mt p1 q2) (c : Mt p2 q1) (d : Mt p2 q2) : False := by
  simp only [Mt, Up] at *; grind

theorem no_mix' (p1 p2 q1 q2 : Two) (h1 : q1.1 = q2.1) (h2 : q1.2.1 ≠ q2.2.1) (h3 : p1.1.1 ≠ p2.1.1) (a : Mt p1 q1)
    (b : Mt p1 q2) (c : Mt p2 q1) (d : Mt p2 q2) : False := by
  simp only [Mt, Up] at *; grind

theorem side (a b q : Two) (h : a.1.1 = b.1.1) (hb : BlueEq a b) (h1 : Mt a q) (h2 : Mt b q) : q.1.1 = a.1.1 := by
  simp only [Mt, Up, BlueEq] at *; grind

theorem side' (a b q : Two) (h : a.1.1 = b.1.1) (hb : BlueEq a b) (h1 : Mt q a) (h2 : Mt q b) : q.1.1 = a.1.1 := by
  simp only [Mt, Up, BlueEq] at *; grind

theorem bool3 (a b c : Bool) (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by cases a <;> cases b <;> cases c <;> simp_all

/-- at most two points of a clique in one fibre are on the same side -/
theorem no_three (x y z : Two) (h1 : x.1.1 = y.1.1) (h2 : x.1.1 = z.1.1) (a : BlueEq x y) (b : BlueEq x z)
    (c : BlueEq y z) : False := by
  have k1 := bool3 x.2.1 y.2.1 z.2.1
  have k2 := bool3 y.2.1 x.2.1 z.2.1
  have k3 := bool3 z.2.1 x.2.1 y.2.1
  simp only [Up, BlueEq] at *; grind

def istar (a b d : Two) : Fin 3 := if a.1.2 = b.1.2 then a.1.2 else if d.2.2 = b.2.2 then a.1.2 else b.1.2

theorem after_three (a b d q : Two) (h : a.1.1 = b.1.1) (hd : d.1.1 ≠ a.1.1) (hb : BlueEq a b) (h1 : Mt a q)
    (h2 : Mt b q) (h3 : Mt d q) : q = ((a.1.1, istar a b d + 1), (d.2.1, d.2.2 + 1)) := by
  have hs := side a b q h hb h1 h2
  simp only [Mt, Up, BlueEq, istar] at *; grind

theorem before_three (a b d q : Two) (h : a.1.1 = b.1.1) (hd : d.1.1 ≠ a.1.1) (hb : BlueEq a b) (h1 : Mt q a)
    (h2 : Mt q b) (h3 : Mt q d) : q = ((a.1.1, istar a b d + 2), (d.2.1, d.2.2 + 2)) := by
  have hs := side' a b q h hb h1 h2
  simp only [Mt, Up, BlueEq, istar] at *; grind

theorem mr_of (i c : Fin 3) (r : Rl) (h : r.1 = i ∨ r.2 = c) : Mr r (i+1, c+1) ∧ Mr (i+2, c+2) r := by
  revert i c r; decide

theorem same_of (a b : Rl) (h1 : ¬ Mr a b) (h2 : ¬ Mr b a) : a = b := by
  revert a b; decide

/-! ### One fibre -/

/-- The relaxed label `r` may stand for the clique `F`: it is the label of a point of `F`; or two points of `F` differ
only on the second level and `r` has their first index; or two points on different sides have the same second index and
`r` has it; or at most one label follows all of `F`, at most one precedes all of `F`, and `r` fits to both. -/
def Jst (F : Finset Two) (r : Rl) : Prop :=
  (∃ p ∈ F, r = rel p) ∨
  (∃ p ∈ F, ∃ q ∈ F, p.1 = q.1 ∧ p.2.1 ≠ q.2.1 ∧ r.1 = p.1.2) ∨
  (∃ p ∈ F, ∃ q ∈ F, p.1.1 ≠ q.1.1 ∧ p.2.2 = q.2.2 ∧ r.2 = p.2.2) ∨
  ((∃ p ∈ F, ∃ q ∈ F, p ≠ q) ∧ (∀ q, (∀ p ∈ F, Mt p q) → Mr r (rel q)) ∧ (∀ q, (∀ p ∈ F, Mt q p) → Mr (rel q) r) ∧
    (∀ q q', (∀ p ∈ F, Mt p q) → (∀ p ∈ F, Mt p q') → q = q') ∧
    (∀ q q', (∀ p ∈ F, Mt q p) → (∀ p ∈ F, Mt q' p) → q = q'))

theorem cross {F G : Finset Two} {r r' : Rl} (hF : Jst F r) (hG : Jst G r') (h : ∀ p ∈ F, ∀ q ∈ G, Mt p q) :
    Mr r r' := by
  rcases hF with ⟨p, hp, rfl⟩ | ⟨p1, hp1, p2, hp2, e1, e2, e3⟩ | ⟨p1, hp1, p2, hp2, e1, e2, e3⟩ |
    ⟨⟨p1, hp1, p2, hp2, ne⟩, a1, a2, a3, a4⟩
  · rcases hG with ⟨q, hq, rfl⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨_, b1, b2, b3, b4⟩
    · exact (h p hp q hq).mr
    · exact Or.inl (by rw [f3]; exact up_first p q1 q2 f1 f2 (h p hp q1 hq1) (h p hp q2 hq2))
    · exact Or.inr (by rw [f3]; exact up_second p q1 q2 f1 f2 (h p hp q1 hq1) (h p hp q2 hq2))
    · exact b2 p (h p hp)
  · rcases hG with ⟨q, hq, rfl⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨_, b1, b2, b3, b4⟩
    · exact Or.inl (by rw [e3]; exact up_first' q p1 p2 e1 e2 (h p1 hp1 q hq) (h p2 hp2 q hq))
    · exact Or.inl (by rw [e3, f3]; exact up_first p1 q1 q2 f1 f2 (h p1 hp1 q1 hq1) (h p1 hp1 q2 hq2))
    · exact (no_mix p1 p2 q1 q2 e1 e2 f1 (h p1 hp1 q1 hq1) (h p1 hp1 q2 hq2) (h p2 hp2 q1 hq1) (h p2 hp2 q2 hq2)).elim
    · exact (e2 (by rw [b4 p1 p2 (h p1 hp1) (h p2 hp2)])).elim
  · rcases hG with ⟨q, hq, rfl⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨_, b1, b2, b3, b4⟩
    · exact Or.inr (by rw [e3]; exact up_second' q p1 p2 e1 e2 (h p1 hp1 q hq) (h p2 hp2 q hq))
    · exact (no_mix' p1 p2 q1 q2 f1 f2 e1 (h p1 hp1 q1 hq1) (h p1 hp1 q2 hq2) (h p2 hp2 q1 hq1) (h p2 hp2 q2 hq2)).elim
    · exact Or.inr (by rw [e3, f3]; exact up_second p1 q1 q2 f1 f2 (h p1 hp1 q1 hq1) (h p1 hp1 q2 hq2))
    · exact (e1 (by rw [b4 p1 p2 (h p1 hp1) (h p2 hp2)])).elim
  · have same : ∀ q1 ∈ G, ∀ q2 ∈ G, q1 = q2 := fun q1 h1 q2 h2 => a3 q1 q2 (fun p hp => h p hp q1 h1) (fun p hp => h p hp q2 h2)
    rcases hG with ⟨q, hq, rfl⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨q1, hq1, q2, hq2, f1, f2, f3⟩ | ⟨⟨q1, hq1, q2, hq2, ne'⟩, _⟩
    · exact a1 q (fun p hp => h p hp q hq)
    · exact (f2 (by rw [same q1 hq1 q2 hq2])).elim
    · exact (f1 (by rw [same q1 hq1 q2 hq2])).elim
    · exact (ne' (same q1 hq1 q2 hq2)).elim

/-- Every blue clique of a fibre has a list of relaxed labels that may stand for it. -/
theorem exists_list (F : Finset Two) (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → BlueEq p q) :
    ∃ L : List Rl, L.length = F.card ∧ L.Pairwise Mr ∧ (∀ r ∈ L, Jst F r) ∧ ∀ p, F = {p} → L = [rel p] := by
  rcases (by omega : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ 3 ≤ F.card) with h | h | h | h
  · refine ⟨[], h.symm, List.Pairwise.nil, by simp, ?_⟩
    rintro p rfl; simp at h
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨[rel p], by simp, List.pairwise_singleton _ _, fun r hr => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton] at hr
      exact Or.inl ⟨p, Finset.mem_singleton_self p, hr⟩
    · rw [Finset.singleton_inj.mp hq]
  · obtain ⟨p, q, ne, rfl⟩ := Finset.card_eq_two.mp h
    have hp : p ∈ ({p, q} : Finset Two) := by simp
    have hq : q ∈ ({p, q} : Finset Two) := by simp
    have no1 : ∀ a, ({p, q} : Finset Two) ≠ {a} := fun a e => by rw [e] at h; simp at h
    by_cases h1 : Mr (rel p) (rel q)
    · refine ⟨[rel p, rel q], h.symm, by simpa using h1, fun r hr => ?_, fun a e => (no1 a e).elim⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
    by_cases h2 : Mr (rel q) (rel p)
    · refine ⟨[rel q, rel p], h.symm, by simpa using h2, fun r hr => ?_, fun a e => (no1 a e).elim⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
    have e := same_of _ _ h1 h2
    have e1 : p.1.2 = q.1.2 := show (rel p).1 = (rel q).1 by rw [e]
    have e2 : p.2.2 = q.2.2 := show (rel p).2 = (rel q).2 by rw [e]
    by_cases hs : p.1.1 = q.1.1
    · have ht : p.2.1 ≠ q.2.1 := fun ht => ne (Prod.ext (Prod.ext hs e1) (Prod.ext ht e2))
      refine ⟨[(p.1.2, p.2.2), (p.1.2, p.2.2 + 1)], h.symm, by simp [Mr], fun r hr => ?_, fun a e => (no1 a e).elim⟩
      refine Or.inr (Or.inl ⟨p, hp, q, hq, Prod.ext hs e1, ht, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · refine ⟨[(p.1.2, p.2.2), (p.1.2 + 1, p.2.2)], h.symm, by simp [Mr], fun r hr => ?_, fun a e => (no1 a e).elim⟩
      refine Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hs, e2, ?_⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
  · have no1 : ∀ a, F ≠ {a} := fun a e => by rw [e] at h; simp at h
    -- the two sides
    have two : ∀ s, (F.filter fun p => p.1.1 = s).card ≤ 2 := fun s => by
      by_contra h3
      obtain ⟨x, y, z, hx, hy, hz, n1, n2, n3⟩ := Finset.two_lt_card_iff.mp
        (show 2 < (F.filter fun p => p.1.1 = s).card by omega)
      rw [Finset.mem_filter] at hx hy hz
      exact no_three x y z (hx.2.trans hy.2.symm) (hx.2.trans hz.2.symm) (hF x hx.1 y hy.1 n1) (hF x hx.1 z hz.1 n2)
        (hF y hy.1 z hz.1 n3)
    have sum : (F.filter fun p => p.1.1 = false).card + (F.filter fun p => p.1.1 = true).card = F.card := by
      have := Finset.card_filter_add_card_filter_not (s := F) (fun p : Two => p.1.1 = false)
      simpa using this
    have h1 := two false
    have h2 := two true
    have key : ∃ s, (F.filter fun p => p.1.1 = s).card = 2 ∧ 1 ≤ (F.filter fun p => p.1.1 = !s).card ∧
        F.card = 2 + (F.filter fun p => p.1.1 = !s).card := by
      by_cases h3 : (F.filter fun p => p.1.1 = false).card = 2
      · exact ⟨false, h3, by simp only [Bool.not_false]; omega, by simp only [Bool.not_false]; omega⟩
      · exact ⟨true, by omega, by simp only [Bool.not_true]; omega, by simp only [Bool.not_true]; omega⟩
    obtain ⟨s, k1, k2, k3⟩ := key
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (show 1 < (F.filter fun p => p.1.1 = s).card by omega)
    rw [Finset.mem_filter] at ha hb
    have hs : a.1.1 = b.1.1 := ha.2.trans hb.2.symm
    have hab := hF a ha.1 b hb.1 ab
    by_cases h4 : (F.filter fun p => p.1.1 = !s).card = 1
    · obtain ⟨d, hd⟩ := Finset.card_pos.mp k2
      rw [Finset.mem_filter] at hd
      have hda : d.1.1 ≠ a.1.1 := by rw [hd.2, ha.2]; cases s <;> decide
      have A : ∀ q, (∀ p ∈ F, Mt p q) → q = ((a.1.1, istar a b d + 1), (d.2.1, d.2.2 + 1)) := fun q h =>
        after_three a b d q hs hda hab (h a ha.1) (h b hb.1) (h d hd.1)
      have B : ∀ q, (∀ p ∈ F, Mt q p) → q = ((a.1.1, istar a b d + 2), (d.2.1, d.2.2 + 2)) := fun q h =>
        before_three a b d q hs hda hab (h a ha.1) (h b hb.1) (h d hd.1)
      refine ⟨[(istar a b d, d.2.2), (istar a b d, d.2.2 + 1), (istar a b d + 1, d.2.2)], by simp; omega, by simp [Mr],
        fun r hr => ?_, fun a e => (no1 a e).elim⟩
      have hr : r.1 = istar a b d ∨ r.2 = d.2.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hm := mr_of _ _ r hr
      refine Or.inr (Or.inr (Or.inr ⟨⟨a, ha.1, b, hb.1, ab⟩, fun q h => ?_, fun q h => ?_, fun q q' h h' => ?_,
        fun q q' h h' => ?_⟩))
      · rw [A q h]; exact hm.1
      · rw [B q h]; exact hm.2
      · rw [A q h, A q' h']
      · rw [B q h, B q' h']
    · have h5 := two (!s)
      obtain ⟨a', ha', b', hb', ab'⟩ := Finset.one_lt_card.mp (show 1 < (F.filter fun p => p.1.1 = !s).card by omega)
      rw [Finset.mem_filter] at ha' hb'
      have hs' : a'.1.1 = b'.1.1 := ha'.2.trans hb'.2.symm
      have hab' := hF a' ha'.1 b' hb'.1 ab'
      have ne : a'.1.1 ≠ a.1.1 := by rw [ha'.2, ha.2]; cases s <;> decide
      have A : ∀ q, ¬ ∀ p ∈ F, Mt p q := fun q h =>
        ne ((side a' b' q hs' hab' (h a' ha'.1) (h b' hb'.1)).symm.trans (side a b q hs hab (h a ha.1) (h b hb.1)))
      have B : ∀ q, ¬ ∀ p ∈ F, Mt q p := fun q h =>
        ne ((side' a' b' q hs' hab' (h a' ha'.1) (h b' hb'.1)).symm.trans (side' a b q hs hab (h a ha.1) (h b hb.1)))
      refine ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], by simp; omega, by decide, fun r _ => ?_, fun a e => (no1 a e).elim⟩
      exact Or.inr (Or.inr (Or.inr ⟨⟨a, ha.1, b, hb.1, ab⟩, fun q h => (A q h).elim, fun q h => (B q h).elim,
        fun q q' h => (A q h).elim, fun q q' h => (B q h).elim⟩))

end Row9.Blue
