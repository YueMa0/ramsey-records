/-
The red side of the thinned double lift, for every drawing.

The ordered six-fold lift, its use twice in a row and the count "+3 for each level" are J. A. Liu's.  Here the count is
done for the lift in which the pairs that go up on both levels are red over some pairs of base points ("used pairs").
If these pairs of base points contain no triangle, the largest red set has at most `a + 6` points, as without them.
-/
module

public import Row9.Sheets
public import Row9.Labels

@[expose] public section
namespace Row9.Red

open Finset Count

variable {n : ℕ}

/-- What is used of a set of pairwise red points. -/
structure RedSet (D : Drawing n) (T : Finset (Pt n)) : Prop where
  adj : ∀ u ∈ T, ∀ v ∈ T, D.adj u.1 v.1 = false
  lt : ∀ u ∈ T, ∀ v ∈ T, u.1 < v.1 → (Up u.2.1 v.2.1 ↔ Up u.2.2 v.2.2)
  thin : ∀ u ∈ T, ∀ v ∈ T, u.1 < v.1 → Up u.2.1 v.2.1 → D.thin u.1 v.1 = true
  eq : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → ¬ BlueEq u.2 v.2

theorem blueEq_irrefl (p : Two) : ¬ BlueEq p p := by
  rintro (h | h | h | h)
  · exact h rfl
  · exact h.2 rfl
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.1

theorem redSet (D : Drawing n) (T : Finset (Pt n)) (h : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ (lift D).Adj u v) :
    RedSet D T := by
  have lt : ∀ u ∈ T, ∀ v ∈ T, u.1 < v.1 → ¬ BlueLt D u.1 v.1 u.2 v.2 := fun u hu v hv hl hb =>
    h u hu v hv (fun e => absurd hl (by rw [e]; exact lt_irrefl _)) (Or.inl ⟨hl, hb⟩)
  refine ⟨fun u hu v hv => ?_, fun u hu v hv hl => ?_, fun u hu v hv hl h1 => ?_, fun u hu v hv e hb => ?_⟩
  · rcases lt_trichotomy u.1 v.1 with hl | e | hl
    · by_contra hb
      exact lt u hu v hv hl (Or.inl (by simpa using hb))
    · rw [e]; exact D.adj_irrefl _
    · by_contra hb
      rw [D.adj_symm] at hb
      exact lt v hv u hu hl (Or.inl (by simpa using hb))
  · have hb := lt u hu v hv hl
    constructor
    · intro h1; by_contra h2
      exact hb (Or.inr (Or.inl ⟨h1, h2⟩))
    · intro h2; by_contra h1
      exact hb (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · have hb := lt u hu v hv hl
    by_contra h3
    by_cases h2 : Up u.2.2 v.2.2
    · exact hb (Or.inr (Or.inr (Or.inr ⟨h1, h2, by simpa using h3⟩)))
    · exact hb (Or.inr (Or.inl ⟨h1, h2⟩))
  · by_cases e' : u = v
    · subst e'; exact blueEq_irrefl _ hb
    · exact h u hu v hv e' (Or.inr (Or.inr ⟨e, hb⟩))

/-- the relation `o` between two base points -/
def At (o : Ordering) (x y : Fin n) : Prop :=
  match o with
  | .lt => x < y
  | .eq => x = y
  | .gt => y < x

theorem at_places {x y : Fin n} (h : x < y) (z : Fin n) : ∃ o ∈ places, At o.1 z x ∧ At o.2 z y := by
  rcases lt_trichotomy z x with h1 | h1 | h1
  · exact ⟨(.lt, .lt), by simp [places], h1, lt_trans h1 h⟩
  · exact ⟨(.eq, .lt), by simp [places], h1, by rw [h1]; exact h⟩
  rcases lt_trichotomy z y with h2 | h2 | h2
  · exact ⟨(.gt, .lt), by simp [places], h1, h2⟩
  · exact ⟨(.gt, .eq), by simp [places], h1, h2⟩
  · exact ⟨(.gt, .gt), by simp [places], h1, h2⟩

/-- the first-level points with the side `s` -/
def P1 (T : Finset (Pt n)) (s : Bool) : Finset (Fin n × Fin 3) :=
  (T.filter fun z => z.2.1.1 = s).image fun z => (z.1, z.2.1.2)

/-- the first-level points that carry a point with the second side `t` -/
def P2 (T : Finset (Pt n)) (t : Bool) : Finset (Fin n × Lab) :=
  (T.filter fun z => z.2.2.1 = t).image fun z => (z.1, z.2.1)

theorem mem_P1 {T : Finset (Pt n)} {s : Bool} {x : Fin n} {i : Fin 3} :
    (x, i) ∈ P1 T s ↔ ∃ l, (x, ((s, i), l)) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x', ⟨⟨s', i'⟩, l⟩⟩, hz, e⟩ := mem_image.mp h
    simp only [mem_filter, Prod.mk.injEq] at e hz
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hz, rfl⟩ := hz
    exact ⟨l, hz⟩
  · rintro ⟨l, h⟩
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem mem_P2 {T : Finset (Pt n)} {t : Bool} {x : Fin n} {p : Lab} :
    (x, p) ∈ P2 T t ↔ ∃ c, (x, (p, (t, c))) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x', ⟨p', ⟨t', c⟩⟩⟩, hz, e⟩ := mem_image.mp h
    simp only [mem_filter, Prod.mk.injEq] at e hz
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hz, rfl⟩ := hz
    exact ⟨c, hz⟩
  · rintro ⟨c, h⟩
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- a used pair with the second side `t` -/
def Used (T : Finset (Pt n)) (t : Bool) : Prop :=
  ∃ x y p c, x < y ∧ (x, (p, (t, c))) ∈ T ∧ (y, (nx p, (t, c + 1))) ∈ T

/-- two fibres on the sheet `s` that fit together at two places -/
def Twice (T : Finset (Pt n)) (s : Bool) : Prop :=
  ∃ x y i k, x < y ∧ i ≠ k ∧ (x, i) ∈ P1 T s ∧ (y, i + 1) ∈ P1 T s ∧ (x, k) ∈ P1 T s ∧ (y, k + 1) ∈ P1 T s

/-- two full fibres on the sheet `s` -/
def Full (T : Finset (Pt n)) (s : Bool) : Prop :=
  ∃ x y, x < y ∧ ∀ i, (x, i) ∈ P1 T s ∧ (y, i) ∈ P1 T s

namespace RedSet
variable {D : Drawing n} {T : Finset (Pt n)} (R : RedSet D T)
include R

theorem rel {o : Ordering} {u v : Pt n} (hu : u ∈ T) (hv : v ∈ T) (h : At o u.1 v.1) : Rel o u.2 v.2 := by
  cases o with
  | lt => exact R.lt u hu v hv h
  | eq => exact R.eq u hu v hv h
  | gt => exact R.lt v hv u hu h

/-- over one base point the first side is constant -/
theorem side {x : Fin n} {s s' : Bool} {i i' : Fin 3} {l l' : Lab} (h : (x, ((s, i), l)) ∈ T)
    (h' : (x, ((s', i'), l')) ∈ T) : s = s' := by
  by_contra e
  exact R.eq _ h _ h' rfl (Or.inl e)

/-- over one first-level point the second side is constant -/
theorem side2 {x : Fin n} {p : Lab} {t t' : Bool} {c c' : Fin 3} (h : (x, (p, (t, c))) ∈ T)
    (h' : (x, (p, (t', c'))) ∈ T) : t = t' := by
  by_contra e
  exact R.eq _ h _ h' rfl (Or.inr (Or.inl ⟨rfl, e⟩))

/-- two points over `x < y` that go up on the first level are a used pair -/
theorem up {x y : Fin n} (hl : x < y) {s : Bool} {i : Fin 3} {l l' : Lab} (h : (x, ((s, i), l)) ∈ T)
    (h' : (y, ((s, i + 1), l')) ∈ T) : l' = nx l ∧ D.thin x y = true :=
  have h1 : Up (s, i) (s, i + 1) := ⟨rfl, rfl⟩
  ⟨(up_iff _ _).mp ((R.lt _ h _ h' hl).mp h1), R.thin _ h _ h' hl h1⟩

theorem used {x y : Fin n} (hl : x < y) {s : Bool} {i : Fin 3} {l l' : Lab} (h : (x, ((s, i), l)) ∈ T)
    (h' : (y, ((s, i + 1), l')) ∈ T) : Used T l.1 := by
  obtain ⟨rfl, _⟩ := R.up hl h h'
  exact ⟨x, y, (s, i), l.2, hl, h, h'⟩

/-! ### Level two -/

/-- Beside a used pair every first-level point of the same second side carries one point. -/
theorem level_two_used {t : Bool} (h : Used T t) : (T.filter fun z => z.2.2.1 = t).card = (P2 T t).card := by
  obtain ⟨x, y, p, c, hl, hp, hq⟩ := h
  refine (card_image_of_injOn ?_).symm
  rintro ⟨z, ⟨r, ⟨t1, c1⟩⟩⟩ hz ⟨z', ⟨r', ⟨t2, c2⟩⟩⟩ hz' e
  simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at e hz hz'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨hz, e1⟩ := hz
  obtain ⟨hz', e2⟩ := hz'
  rw [e1] at hz ⊢
  rw [e2] at hz' ⊢
  obtain ⟨o, ho, o1, o2⟩ := at_places hl z
  have := lab_one o ho (p, (t, c)) (r, (t, c1)) c2 rfl (R.rel hz hp o1) (R.rel hz hq o2) (R.rel hz' hp o1)
    (R.rel hz' hq o2)
  have this : c1 = c2 := this
  rw [this]

/-- Without a used pair on the second side `t` there is at most one more point than first-level points there, or a
full fibre and nothing else. -/
theorem level_two_free {t : Bool} (h : ¬ Used T t) :
    (T.filter fun z => z.2.2.1 = t).card ≤ (P2 T t).card + 1 ∨
      ((P2 T t).card = 1 ∧ (T.filter fun z => z.2.2.1 = t).card = 3) := by
  let U : Finset ((Fin n × Lab) × Fin 3) := (T.filter fun z => z.2.2.1 = t).image fun z => ((z.1, z.2.1), z.2.2.2)
  have mU : ∀ x p c, ((x, p), c) ∈ U ↔ (x, (p, (t, c))) ∈ T := fun x p c => by
    constructor
    · intro h
      obtain ⟨⟨x', ⟨p', ⟨t', c'⟩⟩⟩, hz, e⟩ := mem_image.mp h
      simp only [mem_filter, Prod.mk.injEq] at e hz
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      obtain ⟨hz, rfl⟩ := hz
      exact hz
    · intro h
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  have cU : U.card = (T.filter fun z => z.2.2.1 = t).card := by
    refine card_image_of_injOn ?_
    rintro ⟨z, ⟨r, ⟨t1, c1⟩⟩⟩ hz ⟨z', ⟨r', ⟨t2, c2⟩⟩⟩ hz' e
    have e1 := (mem_filter.mp hz).2
    have e2 := (mem_filter.mp hz').2
    simp only [Prod.mk.injEq] at e e1 e2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    subst e1 e2
    rfl
  have iU : U.image Prod.fst = P2 T t := by
    rw [image_image]; rfl
  have key := fibres U (fun u v => if u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2.2 < v.2.2) then 1 else 2) (by
    rintro ⟨⟨x, ⟨s, i⟩⟩, c⟩ hu ⟨⟨y, ⟨s', j⟩⟩, d⟩ hv ne e
    have hu := (mU _ _ _).mp hu
    have hv := (mU _ _ _).mp hv
    have two : ∀ c d : Fin 3, d = c + 2 → c = d + 1 := by decide
    have no : ∀ {x y : Fin n} {p q : Lab} {c d : Fin 3}, x < y → (x, (p, (t, c))) ∈ T → (y, (q, (t, d))) ∈ T →
        d ≠ c + 1 := fun hl hu hv e => by
      subst e
      have := (up_iff _ _).mp ((R.lt _ hu _ hv hl).mpr ⟨rfl, rfl⟩)
      have this : _ = nx _ := this
      subst this
      exact h ⟨_, _, _, _, hl, hu, hv⟩
    rcases lt_trichotomy x y with hl | rfl | hl
    · refine no hl hu hv ?_
      simpa [hl] using e
    · obtain rfl := R.side hu hv
      rcases lt_trichotomy i j with hl | rfl | hl
      · refine R.eq _ hu _ hv rfl (Or.inr (Or.inr (Or.inl ⟨hl, rfl, ?_⟩)))
        simpa [hl] using e
      · exact ne rfl
      · refine R.eq _ hu _ hv rfl (Or.inr (Or.inr (Or.inr ⟨hl, rfl, ?_⟩)))
        refine two _ _ ?_
        simpa [hl.not_gt] using e
    · refine no hl hv hu (two _ _ ?_)
      simpa [hl.not_gt, hl.ne'] using e)
  rw [iU, cU] at key
  exact key

/-! ### Level one -/

theorem level_one_free (h : ∀ t, ¬ Used T t) (s : Bool) :
    (P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 1 ∨
      (((P1 T s).image Prod.fst).card = 1 ∧ (P1 T s).card = 3) := by
  refine fibres (P1 T s) (fun x y => if x < y then 1 else 2) ?_
  rintro ⟨x, i⟩ hu ⟨y, j⟩ hv ne e
  obtain ⟨l, hu⟩ := mem_P1.mp hu
  obtain ⟨l', hv⟩ := mem_P1.mp hv
  have two : ∀ c d : Fin 3, d = c + 2 → c = d + 1 := by decide
  rcases lt_or_gt_of_ne ne with hl | hl
  · have e : j = i + 1 := by simpa [show x < y from hl] using e
    subst e
    exact h _ (R.used hl hu hv)
  · have hl : y < x := hl
    have e : i = j + 1 := two _ _ (by simpa [hl.not_gt] using e)
    subst e
    exact h _ (R.used hl hv hu)

/-- One sheet of level one, if the thinned pairs of base points contain no triangle. -/
theorem level_one (ht : D.ThinFree) (s : Bool) :
    (P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 2 ∨
    (Twice T s ∧ ((P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 3 ∨
      ((P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 4 ∧ Full T s))) := by
  have th : ∀ x y, x ≠ y → 2 ≤ (fib (P1 T s) x).card → 2 ≤ (fib (P1 T s) y).card → D.thin x y = true := by
    have : ∀ x y, x < y → 2 ≤ (fib (P1 T s) x).card → 2 ≤ (fib (P1 T s) y).card → D.thin x y = true := by
      intro x y hl h1 h2
      obtain ⟨i, hi, hj⟩ := fit_one _ _ h1 h2
      obtain ⟨l, hu⟩ := mem_P1.mp (mem_fib.mp hi)
      obtain ⟨l', hv⟩ := mem_P1.mp (mem_fib.mp hj)
      exact (R.up hl hu hv).2
    intro x y ne h1 h2
    rcases lt_or_gt_of_ne ne with hl | hl
    · exact this x y hl h1 h2
    · rw [D.thin_symm]; exact this y x hl h2 h1
  have key := sum_two ((P1 T s).image Prod.fst) (fun x => (fib (P1 T s) x).card) (fun x _ => fib_le _ x)
    (fun a _ b _ c _ ab ac bc ha hb hc => ht a b c (th a b ab ha hb) (th b c bc hb hc) (th a c ac ha hc))
  rw [← card_fib] at key
  rcases key with key | ⟨a, _, b, _, ne, h5, key⟩
  · exact Or.inl key
  right
  have ha := fib_le (P1 T s) a
  have hb := fib_le (P1 T s) b
  have main : ∀ x y, x < y → 5 ≤ (fib (P1 T s) x).card + (fib (P1 T s) y).card →
      (P1 T s).card + 2 ≤ ((P1 T s).image Prod.fst).card + ((fib (P1 T s) x).card + (fib (P1 T s) y).card) →
      (Twice T s ∧ ((P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 3 ∨
        ((P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 4 ∧ Full T s))) := fun x y hl h5 key => by
    obtain ⟨i, k, ne, h1, h2, h3, h4⟩ := fit_two _ _ h5
    have hx := fib_le (P1 T s) x
    have hy := fib_le (P1 T s) y
    refine ⟨⟨x, y, i, k, hl, ne, mem_fib.mp h1, mem_fib.mp h2, mem_fib.mp h3, mem_fib.mp h4⟩, ?_⟩
    by_cases h6 : 6 ≤ (fib (P1 T s) x).card + (fib (P1 T s) y).card
    · right
      refine ⟨by omega, x, y, hl, fun i => ?_⟩
      obtain ⟨h7, h8⟩ := fit_three _ _ h6 i
      exact ⟨mem_fib.mp h7, mem_fib.mp h8⟩
    · left; omega
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact main a b hl h5 key
  · exact main b a hl (by omega) (by omega)

/-! ### The counts of points, first-level points and base points -/

omit R in
theorem count_points : T.card = (T.filter fun z => z.2.2.1 = false).card + (T.filter fun z => z.2.2.1 = true).card := by
  rw [← card_filter_add_card_filter_not (s := T) (fun z => z.2.2.1 = false)]
  simp only [Bool.not_eq_false]

theorem count_first : (P2 T false).card + (P2 T true).card ≤ (P1 T false).card + (P1 T true).card := by
  rw [← card_union_of_disjoint]
  · have sub : P2 T false ∪ P2 T true ⊆
        (P1 T false).image (fun u => (u.1, (false, u.2))) ∪ (P1 T true).image (fun u => (u.1, (true, u.2))) := by
      rintro ⟨x, ⟨s, i⟩⟩ h
      have : ∃ l, (x, ((s, i), l)) ∈ T := by
        rcases mem_union.mp h with h | h
        · obtain ⟨c, h⟩ := mem_P2.mp h; exact ⟨_, h⟩
        · obtain ⟨c, h⟩ := mem_P2.mp h; exact ⟨_, h⟩
      have h := mem_P1.mpr this
      cases s with
      | false => exact mem_union_left _ (mem_image.mpr ⟨_, h, rfl⟩)
      | true => exact mem_union_right _ (mem_image.mpr ⟨_, h, rfl⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  · rw [disjoint_left]
    rintro ⟨x, p⟩ h h'
    obtain ⟨c, h⟩ := mem_P2.mp h
    obtain ⟨c', h'⟩ := mem_P2.mp h'
    exact absurd (R.side2 h h') (by decide)

theorem count_base : ((P1 T false).image Prod.fst).card + ((P1 T true).image Prod.fst).card ≤
    (T.image Prod.fst).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro x h
    rcases mem_union.mp h with h | h <;>
    · obtain ⟨⟨x, i⟩, h1, rfl⟩ := mem_image.mp h
      obtain ⟨l, h2⟩ := mem_P1.mp h1
      exact mem_image.mpr ⟨_, h2, rfl⟩
  · rw [disjoint_left]
    intro x h h'
    obtain ⟨⟨x, i⟩, h1, rfl⟩ := mem_image.mp h
    obtain ⟨⟨x', i'⟩, h2, e⟩ := mem_image.mp h'
    obtain ⟨l, h3⟩ := mem_P1.mp h1
    obtain ⟨l', h4⟩ := mem_P1.mp h2
    have e : x' = x := e
    subst e
    exact absurd (R.side h3 h4) (by decide)

/-! ### Two fibres that fit together twice -/

/-- Two used pairs over the same base points with the same sides `s`, `t`: no point has the sides `!s`, `t`. -/
theorem no_sector {x y : Fin n} (hl : x < y) {s t : Bool} {i k c d : Fin 3} (ne : i ≠ k)
    (h1 : (x, ((s, i), (t, c))) ∈ T) (h2 : (y, ((s, i + 1), (t, c + 1))) ∈ T)
    (h3 : (x, ((s, k), (t, d))) ∈ T) (h4 : (y, ((s, k + 1), (t, d + 1))) ∈ T) (z : Fin n) (j c' : Fin 3) :
    (z, ((!s, j), (t, c'))) ∉ T := by
  intro hz
  obtain ⟨o, ho, o1, o2⟩ := at_places hl z
  exact lab_two t c d c' (lab_ne ne (R.rel (o := .lt) h1 h4 hl)) o ho (sep_of (R.rel hz h1 o1))
    (sep_of (R.rel hz h2 o2)) (sep_of (R.rel hz h3 o1)) (sep_of (R.rel hz h4 o2))

theorem twice_sector {s t : Bool} (hn : ¬ Used T (!t)) (h : Twice T s) (z : Fin n) (j c' : Fin 3) :
    (z, ((!s, j), (t, c'))) ∉ T := by
  obtain ⟨x, y, i, k, hl, ne, h1, h2, h3, h4⟩ := h
  obtain ⟨⟨t1, c⟩, h1⟩ := mem_P1.mp h1
  obtain ⟨l2, h2⟩ := mem_P1.mp h2
  obtain ⟨⟨t3, d⟩, h3⟩ := mem_P1.mp h3
  obtain ⟨l4, h4⟩ := mem_P1.mp h4
  have only : ∀ t', Used T t' → t' = t := fun t' h => by
    by_contra e
    exact hn (Bool.eq_not.mpr e ▸ h)
  obtain rfl : t1 = t := only _ (R.used hl h1 h2)
  obtain rfl : t3 = t1 := only _ (R.used hl h3 h4)
  obtain ⟨rfl, _⟩ := R.up hl h1 h2
  obtain ⟨rfl, _⟩ := R.up hl h3 h4
  exact R.no_sector hl ne h1 h2 h3 h4 z j c'

/-- Two full fibres on one sheet: both second sides have used pairs. -/
theorem full_used {s : Bool} (h : Full T s) (t : Bool) : Used T t := by
  by_contra hn
  obtain ⟨x, y, hl, hf⟩ := h
  have hx : ∀ i, ∃ c, (x, ((s, i), (!t, c))) ∈ T ∧ (y, (nx (s, i), nx (!t, c))) ∈ T := fun i => by
    obtain ⟨⟨t1, c⟩, h1⟩ := mem_P1.mp (hf i).1
    obtain ⟨l, h2⟩ := mem_P1.mp (hf (i + 1)).2
    obtain rfl : t1 = !t := Bool.eq_not.mpr fun e => hn (e ▸ R.used hl h1 h2)
    obtain ⟨rfl, _⟩ := R.up hl h1 h2
    exact ⟨c, h1, h2⟩
  choose c h1 h2 using hx
  exact lab_three s (!t) c (fun i j => R.rel (o := .eq) (h1 i) (h1 j) rfl)
    (fun i j => R.rel (o := .lt) (h1 i) (h2 j) hl)

/-- Two full fibres on one sheet: on the other sheet no two fibres fit together twice. -/
theorem full_twice {s : Bool} (h : Full T s) (h' : Twice T (!s)) : False := by
  obtain ⟨x, y, hl, hf⟩ := h
  have hx : ∀ i, ∃ l, (x, ((s, i), l)) ∈ T ∧ (y, (nx (s, i), nx l)) ∈ T := fun i => by
    obtain ⟨l, h1⟩ := mem_P1.mp (hf i).1
    obtain ⟨l', h2⟩ := mem_P1.mp (hf (i + 1)).2
    obtain ⟨rfl, _⟩ := R.up hl h1 h2
    exact ⟨l, h1, h2⟩
  choose l h1 h2 using hx
  obtain ⟨x', y', i, k, hl', ne, h3, h4, h5, _⟩ := h'
  obtain ⟨q, h3⟩ := mem_P1.mp h3
  obtain ⟨r, h4⟩ := mem_P1.mp h4
  obtain ⟨q', h5⟩ := mem_P1.mp h5
  obtain ⟨o, ho, o1, o2⟩ := at_places hl x'
  obtain rfl : q = q' := lab_four s l (fun i j => R.rel (o := .eq) (h1 i) (h1 j) rfl)
    (fun i j => R.rel (o := .lt) (h1 i) (h2 j) hl) o ho q
    (fun j => ⟨sep_of (R.rel h3 (h1 j) o1), sep_of (R.rel h3 (h2 j) o2)⟩)
    q' (fun j => ⟨sep_of (R.rel h5 (h1 j) o1), sep_of (R.rel h5 (h2 j) o2)⟩)
  obtain ⟨rfl, _⟩ := R.up hl' h3 h4
  have := ((R.lt _ h5 _ h4 hl').mpr ⟨rfl, rfl⟩).2
  have cancel : ∀ i k : Fin 3, i + 1 = k + 1 → i = k := by decide
  exact ne (cancel _ _ this)

/-! ### The bound -/

omit R in
theorem card_points (t : Bool) :
    T.card = (T.filter fun z => z.2.2.1 = t).card + (T.filter fun z => z.2.2.1 = !t).card := by
  have := count_points (T := T)
  cases t with
  | false => exact this
  | true => rw [Nat.add_comm]; exact this

theorem card_first (t s : Bool) : (P2 T t).card + (P2 T !t).card ≤ (P1 T s).card + (P1 T !s).card := by
  have := R.count_first
  cases t <;> cases s <;> simp only [Bool.not_false, Bool.not_true] <;> omega

theorem card_base (s : Bool) : ((P1 T s).image Prod.fst).card + ((P1 T !s).image Prod.fst).card ≤
    (T.image Prod.fst).card := by
  have := R.count_base
  cases s <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- Used pairs on one second side only. -/
theorem card_one (ht : D.ThinFree) {t : Bool} (hu : Used T t) (hn : ¬ Used T (!t)) :
    T.card ≤ (T.image Prod.fst).card + 6 := by
  have c1 := card_points (T := T) t
  have c2 := R.level_two_used hu
  have c3 := R.level_two_free hn
  by_cases tw : ∃ s, Twice T s
  · obtain ⟨s, h⟩ := tw
    have sec := R.twice_sector hn h
    have c4 := R.card_first t s
    have c5 := R.card_base s
    have c6 : (P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 3 := by
      rcases R.level_one ht s with h | ⟨_, h | ⟨_, h⟩⟩
      · omega
      · exact h
      · exact absurd (R.full_used h _) hn
    have side : ∀ x i l, (x, ((!s, i), l)) ∈ T → l.1 = !t := fun x i l h =>
      Bool.eq_not.mpr fun e => sec x i l.2 (by rw [← e]; exact h)
    have c7 : (P1 T !s).card ≤ ((P1 T !s).image Prod.fst).card + 2 := by
      rcases R.level_one ht (!s) with h | ⟨⟨x, y, i, _, hl, _, h1, h2, _⟩, _⟩
      · exact h
      · obtain ⟨l, h1⟩ := mem_P1.mp h1
        obtain ⟨l', h2⟩ := mem_P1.mp h2
        exact absurd (side _ _ _ h1 ▸ R.used hl h1 h2) hn
    have c8 : (P1 T !s).card ≤ (P2 T !t).card := by
      refine card_le_card_of_injOn (fun u => (u.1, (!s, u.2))) ?_ ?_
      · rintro ⟨x, i⟩ h
        obtain ⟨l, h⟩ := mem_P1.mp h
        exact mem_P2.mpr ⟨l.2, by rw [← side _ _ _ h]; exact h⟩
      · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ e
        simp only [Prod.mk.injEq] at e
        exact Prod.ext e.1 e.2.2
    have c9 : 1 ≤ (P1 T !s).card → 1 ≤ ((P1 T !s).image Prod.fst).card := fun h =>
      card_pos.mpr ((card_pos.mp h).image _)
    omega
  · have c4 := R.card_first t false
    have c5 := R.card_base false
    have c6 : ∀ s, (P1 T s).card ≤ ((P1 T s).image Prod.fst).card + 2 := fun s =>
      (R.level_one ht s).resolve_right fun h => tw ⟨s, h.1⟩
    have := c6 false
    have := c6 (!false)
    omega

/-- A red set has at most six points more than base points, or at most nine points. -/
theorem card_le (ht : D.ThinFree) : T.card ≤ (T.image Prod.fst).card + 6 ∨ T.card ≤ 9 := by
  by_cases h0 : Used T false
  · left
    by_cases h1 : Used T true
    · have c1 := card_points (T := T) false
      have c2 := R.level_two_used h0
      have c3 := R.level_two_used h1
      have c4 := R.card_first false false
      have c5 := R.card_base false
      simp only [Bool.not_false] at c1 c4 c5
      rcases R.level_one ht false with h | ⟨a, h | ⟨h, b⟩⟩ <;>
        rcases R.level_one ht true with h' | ⟨a', h' | ⟨h', b'⟩⟩
      all_goals first
        | omega
        | exact (R.full_twice b a').elim
        | exact (R.full_twice b' a).elim
    · exact R.card_one ht h0 h1
  · by_cases h1 : Used T true
    · left; exact R.card_one ht h1 h0
    · have free : ∀ t, ¬ Used T t := fun t => by cases t <;> assumption
      have c1 := card_points (T := T) false
      have c2 := R.level_two_free h0
      have c3 := R.level_two_free h1
      have c4 := R.card_first false false
      have c5 := R.card_base false
      have c6 := R.level_one_free free false
      have c7 := R.level_one_free free true
      simp only [Bool.not_false] at c1 c4 c5
      omega

end RedSet

end Red

/-- **The red side.**  If every independent set of the base graph has at most `a` points, `a ≥ 3`, and the thinned pairs
contain no triangle, then `a + 7` points of the thinned double lift are never pairwise red. -/
theorem red_free {n : ℕ} (D : Drawing n) (a : ℕ) (ha : 3 ≤ a) (hi : D.IndepLe a) (ht : D.ThinFree) :
    (lift D)ᶜ.CliqueFree (a + 7) := by
  intro T hT
  obtain ⟨hcl, hc⟩ := (SimpleGraph.isNClique_iff _).mp hT
  have R := Red.redSet D T fun u hu v hv ne => ((SimpleGraph.compl_adj _ u v).mp (hcl hu hv ne)).2
  have h1 : (T.image Prod.fst).card ≤ a := hi _ fun x hx y hy => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact R.adj u hu v hv
  have := R.card_le ht
  omega

end Row9
