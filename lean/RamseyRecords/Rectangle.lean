/- No all-blue rectangle between two blue pairs.  The kernel only looks at the common blue neighbours of a pair. -/
import RamseyRecords.Tables
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
namespace RamseyRecords
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

/-- Positions of kind j joined in blue to both a and b of kind i. -/
def both (i j : Kind) (a b : Pos) : List Pos :=
  (List.finRange 8).filter fun c => valid j c && !step i j a c && !step i j b c

theorem both_red : ∀ i j, allowed i j = true → ∀ a b, valid i a = true → valid i b = true →
    a ≠ b → within i a b = false →
    ((both i j a b).all fun c => (both i j a b).all fun d => c == d || within j c d) = true := by
  decide +kernel

theorem rectB (i j) (al : allowed i j = true) (a b) (va : valid i a = true) (vb : valid i b = true)
    (ab : a ≠ b) (w : within i a b = false) (c d) (vc : valid j c = true) (vd : valid j d = true)
    (cd : c ≠ d) (w' : within j c d = false)
    (ac : step i j a c = false) (ad : step i j a d = false) (bc : step i j b c = false) :
    step i j b d ≠ false := by
  intro bd
  have h := both_red i j al a b va vb ab w
  have mc : c ∈ both i j a b := List.mem_filter.mpr ⟨List.mem_finRange c,by simp [vc,ac,bc]⟩
  have md : d ∈ both i j a b := List.mem_filter.mpr ⟨List.mem_finRange d,by simp [vd,ad,bd]⟩
  have e := List.all_eq_true.mp (List.all_eq_true.mp h c mc) d md
  simp [cd,w'] at e

end RamseyRecords
