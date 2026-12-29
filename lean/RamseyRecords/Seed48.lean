/- A colouring of 48 vertices with no red K_7 and no blue K_4 (so R(7,4) ≥ 49, a known bound), and four disjoint
   blue triangles in it.  Bit 48x+y of `code` is 1 if xy is red. -/
import RamseyRecords.Expand
import RamseyRecords.BitClique
namespace RamseyRecords
open Finset

def code : ℕ := 0x29ebda337cfb14f5ed99be7d8a7af6ccdf3e453d7b666f9fa29ebcb337cf516f5ed99be728b7afeccdf3945bd7f666f9ca2debfb337ce516f57d99bef68b7a3eccdf7b453d9f666fbda29ecfb3375ed14fe7d99baf68a7f3eccdd7b453f9f666ebca297cfb33f5e516be7d997af28bdf3eccbd79456f9f66debca237cfb36f5e519be7d9b7af68cdf3ec53d7b466f9f66f9f662debda37cfb316f5ed9be7d98a7af6cdf3ec453d7b66f9f6a29ebd337cfbd14f5e99be7d68a7afccdf3e945bd7666f9fca2debb337cfe516f5d99be7f28b7aeccdf37945bdf666f9bda2defb337c5ed16f7d99beaf68a73eccdfd7b4539f666febda29cfb337f5ed14e7d99b7af68af3eccdbd7945f9f666debca27cfb336f5e51be7d99b7af28df3ecc5bd794

/-- Rows of the red graph and of the blue graph.  The blue diagonal bit is irrelevant. -/
def red (x : ℕ) : ℕ := code >>> (48*x)
def blue (x : ℕ) : ℕ := (2^48-1) ^^^ (code >>> (48*x))

set_option maxRecDepth 20000
theorem code_sym : ∀ x y : Fin 48, code.testBit (48*x.val+y.val) = code.testBit (48*y.val+x.val) := by
  decide +kernel
theorem code_blue4 : Bit.srch blue 4 (2^48-1) = true := by decide +kernel
theorem code_red7 : Bit.srch red 7 (2^48-1) = true := by decide +kernel

def seed48 : Paint (Fin 48) := fun x y => code.testBit (48*x.val + y.val)

theorem seed48_sym : Symmetric seed48 := code_sym

theorem seed48_free : Free seed48 (orders 7 4) := by
  rintro (_|_) Q q <;> rw [← card_map Fin.valEmbedding]
  · refine Bit.srch_ok 4 _ code_blue4 _ (fun x hx => ?_) (fun x hx y hy ne => ?_)
    · obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      simp [Nat.testBit_two_pow_sub_one,-Nat.reducePow,-Nat.reduceSub]
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      have e : code.testBit (48*u.val + v.val) = false := q u hu v hv (fun h => ne (congrArg _ h))
      change (blue u.val).testBit v.val = true
      rw [blue,Nat.testBit_xor,Nat.testBit_shiftRight,e,Nat.testBit_two_pow_sub_one]
      simp
  · refine Bit.srch_ok 7 _ code_red7 _ (fun x hx => ?_) (fun x hx y hy ne => ?_)
    · obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      simp [Nat.testBit_two_pow_sub_one,-Nat.reducePow,-Nat.reduceSub]
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      have e : code.testBit (48*u.val + v.val) = true := q u hu v hv (fun h => ne (congrArg _ h))
      change (red u.val).testBit v.val = true
      rw [red,Nat.testBit_shiftRight,e]

/-- Kinds 1 to 4: the four blue triangles. -/
def kind48 (v : ℕ) : Kind :=
  if [0,3,6].contains v then 1 else if [1,4,7].contains v then 2 else
  if [2,5,8].contains v then 3 else if [9,12,15].contains v then 4 else 0

theorem suitable48 : Suitable seed48 (fun v => kind48 v.val) := by
  unfold Suitable
  decide +kernel

end RamseyRecords
