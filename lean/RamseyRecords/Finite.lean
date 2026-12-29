/- Finite facts about the tables, all by kernel evaluation.
   The two largest computations are in Rectangle.lean and Common.lean, to keep the memory low. -/
import RamseyRecords.Tables
import Mathlib.Data.List.FinRange
namespace RamseyRecords
open Finset

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem w_sym : ∀ i x y, within i x y = within i y x := by decide +kernel
theorem allow_rev : ∀ i j, allowed i j = true → allowed j i = true := by decide +kernel
theorem step_flip : ∀ i j, i ≠ j → ∀ x y, step i j x y = step j i y x := by decide +kernel

theorem no_red3 :
    ∀ i a b c, within i a b = true → within i a c = true → within i b c ≠ true :=
  by decide +kernel

theorem no_blue4 :
    ∀ i a b c d, valid i a = true → valid i b = true → valid i c = true → valid i d = true →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    within i a b = false → within i a c = false → within i a d = false →
    within i b c = false → within i b d = false → within i c d ≠ false := by decide +kernel

def hits (i : Kind) (a b : Pos) (j : Kind) (c : Pos) :=
  (!step i j a c && !step i j b c) || (!step j i c a && !step j i c b)

def hits3 (i : Kind) (a b c : Pos) (j : Kind) (d : Pos) :=
  (!step i j a d && !step i j b d && !step i j c d) ||
  (!step j i d a && !step j i d b && !step j i d c)

theorem singleB : ∀ i j, allowed i j = true → ∀ a b, valid i a = true → valid j b = true →
    step i j a b = false → mark i a ≠ mark j b := by decide +kernel

theorem doubleB : ∀ i j, allowed i j = true → ∀ a b, valid i a = true → valid i b = true →
    a ≠ b → within i a b = false → ∀ c, valid j c = true →
    hits i a b j c = true → miss i a b = mark j c := by decide +kernel

theorem tripleB : ∀ i j, allowed i j = true → ∀ a b c, valid i a = true → valid i b = true →
    valid i c = true → a ≠ b → a ≠ c → b ≠ c →
    within i a b = false → within i a c = false → within i b c = false →
    ∀ d, valid j d = true → hits3 i a b c j d ≠ true := by decide +kernel

end RamseyRecords
