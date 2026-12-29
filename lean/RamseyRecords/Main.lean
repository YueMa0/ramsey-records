/- R(8,10) ≥ 349 and R(8,19) ≥ 1453: two explicit graphs. -/
import RamseyRecords.Red
import RamseyRecords.Blue
import RamseyRecords.Seed48
import RamseyRecords.Seed204
namespace RamseyRecords
open Finset

/-- If H has no red K_7 and no blue K_s, the construction has no red K_8 and no blue K_(3s-2). -/
theorem expand_free {V : Type} [LinearOrder V] {H : Paint V} {f : V → Kind} {s : ℕ}
    (sym : Symmetric H) (old : Free H (orders 7 s)) (hs : 1 ≤ s) (good : Suitable H f) :
    ∀ c Q, safe f Q → Clique (expand H f) c Q → Q.card < orders 8 (3*s-2) c := by
  intro c Q ok q
  cases c
  · obtain ⟨L,_,cl,count⟩ := split sym q ok good
    have a : (L 0).card < s := old false _ (cl 0)
    have b : (L 1).card < s := old false _ (cl 1)
    have d : (L 2).card < s := old false _ (cl 2)
    change Q.card < 3*s-2
    omega
  · have a := red_limit q ok good
    have b : (Bl Q).card < 7 := old true _ (red_base q)
    change Q.card < 8
    omega

/-- A colouring of the pairs of Fin n that has no red K_k and no blue K_l gives a graph. -/
theorem to_graph {n k l : ℕ} (A : Paint (Fin n)) (sym : Symmetric A) (free : Free A (orders k l)) :
    ∃ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y ↔ x ≠ y ∧ A x y = true) ∧
      G.CliqueFree k ∧ Gᶜ.CliqueFree l := by
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ A x y = true
      symm := ⟨fun x y h => ⟨h.1.symm,(sym y x).trans h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨G,fun _ _ => Iff.rfl,?_,?_⟩
  · intro Q q
    have h := free true Q (fun x hx y hy ne => (q.1 hx hy ne).2)
    rw [q.2] at h
    exact lt_irrefl _ h
  · intro Q q
    have h := free false Q (fun x hx y hy ne => by
      have a := (G.compl_adj x y).mp (q.1 hx hy ne)
      exact Bool.eq_false_iff.mpr (fun e => a.2 ⟨ne,e⟩))
    rw [q.2] at h
    exact lt_irrefl _ h

/-- The colouring of Fin n obtained by numbering the vertices of the construction. -/
theorem numbered {V : Type} [LinearOrder V] {H : Paint V} {f : V → Kind} {s n : ℕ}
    (sym : Symmetric H) (old : Free H (orders 7 s)) (hs : 1 ≤ s) (good : Suitable H f)
    (vertex : Fin n → V × Pos) (inj : Function.Injective vertex)
    (ok : ∀ i, valid (f (vertex i).1) (vertex i).2 = true) :
    ∃ G : SimpleGraph (Fin n),
      (∀ x y, G.Adj x y ↔ x ≠ y ∧ expand H f (vertex x) (vertex y) = true) ∧
      G.CliqueFree 8 ∧ Gᶜ.CliqueFree (3*s-2) := by
  apply to_graph (fun x y => expand H f (vertex x) (vertex y))
  · exact fun x y => expand_sym sym f _ _
  · intro c Q q
    let e : Fin n ↪ V × Pos := ⟨vertex,inj⟩
    rw [← card_map e]
    apply expand_free sym old hs good
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ok i
    · intro x hx y hy ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      exact q i hi j hj (fun h => ne (congrArg e h))

/-- The order of the vertices in the graph files: seven copies of the m old vertices, then the eighth positions of the
   old vertices listed in `extra`.  `picked` gives, for each copy and kind, the position used. -/
def vertex (m : ℕ) [NeZero m] (kind : ℕ → Kind) (extra : List ℕ) {n : ℕ} (i : Fin n) : Fin m × Pos :=
  if i.val < 7*m then (Fin.ofNat m i.val,picked (Fin.ofNat 7 (i.val / m)) (kind (i.val % m)))
  else
    let v := extra.getD (i.val - 7*m) 0
    (Fin.ofNat m v,((List.finRange 8).find? fun p =>
      (List.finRange 7).all fun t => picked t (kind v) != p).getD 0)

/-- The number of a vertex in that order. -/
def number (m : ℕ) (kind : ℕ → Kind) (extra : List ℕ) (v : ℕ) (p : Pos) : ℕ :=
  match (List.finRange 7).find? fun t => picked t (kind v) == p with
  | some t => m*t.val + v
  | none => 7*m + extra.idxOf v

/-! ### R(8,10) ≥ 349 -/

def vertex348 : Fin 348 → Fin 48 × Pos := vertex 48 kind48 [0,1,2,3,4,5,6,7,8,9,12,15]

/-- The colouring in graphs/r8_10_348.txt: true = red, false = blue. -/
def colour348 : Paint (Fin 348) := fun x y =>
  expand seed48 (fun v => kind48 v.val) (vertex348 x) (vertex348 y)

theorem number348 : ∀ i : Fin 348,
    number 48 kind48 [0,1,2,3,4,5,6,7,8,9,12,15] (vertex348 i).1.val (vertex348 i).2 = i.val := by
  decide +kernel

theorem valid348 : ∀ i : Fin 348, valid (kind48 (vertex348 i).1.val) (vertex348 i).2 = true := by
  decide +kernel

/-- A graph on 348 vertices with no K_8 whose complement has no K_10: R(8,10) ≥ 349. -/
theorem r8_10 : ∃ G : SimpleGraph (Fin 348),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour348 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 10 :=
  numbered seed48_sym seed48_free (by decide) suitable48 vertex348
    (fun x y e => Fin.ext (by rw [← number348 x,← number348 y,e])) valid348

/-! ### R(8,19) ≥ 1453 -/

def extra204 : List ℕ := [0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,44,45,48,49,182,183,186,187]
def vertex1452 : Fin 1452 → Fin 204 × Pos := vertex 204 kind204 extra204

/-- The colouring in graphs/r8_19_1452.txt: true = red, false = blue. -/
def colour1452 : Paint (Fin 1452) := fun x y =>
  expand seed204 (fun v => kind204 v.val) (vertex1452 x) (vertex1452 y)

theorem number1452 : ∀ i : Fin 1452,
    number 204 kind204 extra204 (vertex1452 i).1.val (vertex1452 i).2 = i.val := by
  decide +kernel

theorem valid1452 : ∀ i : Fin 1452, valid (kind204 (vertex1452 i).1.val) (vertex1452 i).2 = true := by
  decide +kernel

/-- A graph on 1452 vertices with no K_8 whose complement has no K_19: R(8,19) ≥ 1453. -/
theorem r8_19 : ∃ G : SimpleGraph (Fin 1452),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ colour1452 x y = true) ∧ G.CliqueFree 8 ∧ Gᶜ.CliqueFree 19 :=
  numbered seed204_sym seed204_free (by decide) suitable204 vertex1452
    (fun x y e => Fin.ext (by rw [← number1452 x,← number1452 y,e])) valid1452

end RamseyRecords
