/- The construction.  The vertices are pairs (old vertex, position); `f` gives the kind of each old vertex.
   Over an old vertex the colours are those of its table `within`; between two old vertices that are joined in blue
   everything is blue; between two that are joined in red the colours are those of the table `step`. -/
import RamseyRecords.Finite
import RamseyRecords.Rectangle
import RamseyRecords.Common
namespace RamseyRecords
open Finset

variable {V : Type} [LinearOrder V] {H : Paint V} {f : V → Kind} {c : Bool}
  {Q : Finset (V × Pos)}

/-- Each of the kinds 1 to 4 is used on a blue clique of H. -/
def Suitable (H : Paint V) (f : V → Kind) : Prop :=
  ∀ x y, x ≠ y → H x y = true → allowed (f x) (f y) = true

def expand (H : Paint V) (f : V → Kind) : Paint (V × Pos) := fun x y =>
  if x.1 = y.1 then within (f x.1) x.2 y.2 else
  if H x.1 y.1 then
    if x.1 < y.1 then step (f x.1) (f y.1) x.2 y.2
    else step (f y.1) (f x.1) y.2 x.2
  else false

theorem expand_sym (sym : Symmetric H) (f : V → Kind) : Symmetric (expand H f) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · simp [expand,lt,lt.ne,lt.ne',not_lt.mpr lt.le,sym x y]
  · subst y
    simp [expand,w_sym (f x) i j]
  · simp [expand,gt,gt.ne,gt.ne',not_lt.mpr gt.le,sym x y]

/-- Every point of Q is a vertex: position 7 occurs only over old vertices of kind 1 to 4. -/
def safe (f : V → Kind) (Q : Finset (V × Pos)) := ∀ x ∈ Q, valid (f x.1) x.2 = true
abbrev Bl (Q : Finset (V × Pos)) := labels Q
abbrev B (Q : Finset (V × Pos)) := bunch Q

theorem inside (q : Clique (expand H f) c Q) (x : V) : Clique (within (f x)) c (B Q x) := by
  intro i hi j hj ne
  have e := q _ (mem_bunch.mp hi) _ (mem_bunch.mp hj) (by simp [ne])
  simpa [expand] using e

theorem safe_in (s : safe f Q) (x : V) : ∀ i ∈ B Q x, valid (f x) i = true :=
  fun _ hi => s _ (mem_bunch.mp hi)

theorem between (q : Clique (expand H f) c Q) {x y : V} (lt : x < y) (e : H x y = true) :
    ∀ i ∈ B Q x, ∀ j ∈ B Q y, step (f x) (f y) i j = c := by
  intro i hi j hj
  have a := q _ (mem_bunch.mp hi) _ (mem_bunch.mp hj) (by simp [lt.ne])
  simpa [expand,lt,lt.ne,e] using a

theorem red_base (q : Clique (expand H f) true Q) : Clique H true (Bl Q) := by
  intro x hx y hy ne
  obtain ⟨⟨u,i⟩,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨v,j⟩,hv,rfl⟩ := mem_image.mp hy
  change u ≠ v at ne
  cases eq : H u v with
  | true => rfl
  | false =>
    have e := q _ hu _ hv (by simp [ne])
    simp [expand,ne,eq] at e

theorem red_pair (q : Clique (expand H f) true Q) (x : V) : (B Q x).card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp big
  exact no_red3 _ a b d (inside q x a ha b hb ab) (inside q x a ha d hd ad)
    (inside q x b hb d hd bd)

end RamseyRecords
