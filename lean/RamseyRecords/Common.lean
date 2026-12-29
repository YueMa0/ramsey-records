/- Two old vertices with two positions each leave no third old vertex of kind 0, and no three pairwise red points.
   So a red clique with two such old vertices has at most 4+2 = 6 points. -/
import RamseyRecords.Tables
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
namespace RamseyRecords
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def allCodes : List Code :=
  (List.finRange 5).flatMap fun i => (List.finRange 8).map fun x => (i,x)

theorem include_code (i : Kind) (x : Pos) : (i,x) ∈ allCodes := by simp [allCodes]

def testThird (i j : Kind) (a b c d : Pos) (w : Code) : Bool :=
  let u := w.1
  let v := w.2
  let l := step u i v a && step u i v b
  let r := step i u a v && step i u b v
  let s := step u j v c && step u j v d
  let t := step j u c v && step j u d v
  valid u v && ((l && s) || (r && s) || (r && t))

def candidates (i j : Kind) (a b c d : Pos) :=
  allCodes.filter (testThird i j a b c d)

/-- Red between two points outside the doubled labels: in one label, or in two labels of different kinds. -/
def redc (p q : Code) : Bool := if p.1 = q.1 then within p.1 p.2 q.2 else step p.1 q.1 p.2 q.2

/-- No three pairwise red members (the tests are nested so that the kernel sees short lists). -/
def loose (L : List Code) : Bool :=
  L.all fun p => (L.filter (redc p)).all fun q => ((L.filter (redc p)).filter (redc q)).isEmpty

theorem loose_ok {L : List Code} (h : loose L = true) {p q r : Code} (hp : p ∈ L) (hq : q ∈ L)
    (hr : r ∈ L) (pq : redc p q = true) (pr : redc p r = true) (qr : redc q r = true) : False := by
  have a := List.all_eq_true.mp h p hp
  have b := List.all_eq_true.mp a q (List.mem_filter.mpr ⟨hq,pq⟩)
  have e := List.isEmpty_iff.mp b
  have m : r ∈ ((L.filter (redc p)).filter (redc q)) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hr,pr⟩,qr⟩
  rw [e] at m
  cases m

theorem common_bound :
    ∀ i j, allowed i j = true → ∀ a b, within i a b = true →
    ∀ c d, within j c d = true → step i j a c = true → step i j a d = true →
    step i j b c = true → step i j b d = true →
      loose (candidates i j a b c d) = true ∧
      (candidates i j a b c d).all (fun w => w.1 != 0) = true := by
  decide +kernel

end RamseyRecords
