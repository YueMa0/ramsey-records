/- The Mathon-Shearer colouring M(101) of 204 vertices has no monochromatic K_7.
   Its symmetries move every edge to one of four standard edges, and the kernel searches the common neighbourhoods
   of these four.  At the end: four disjoint blue K_6 in it. -/
import RamseyRecords.Expand
import RamseyRecords.BitClique
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
namespace RamseyRecords
open Finset

abbrev F := Fin 101
abbrev W := Option F × Bool

/-- The squares modulo 101 and the nonzero non-squares, as bit masks. -/
def sq : ℕ := 1550432784880709368503235994226
def nsq : ℕ := (2^101-2) ^^^ sq
def qr (i : F) := sq.testBit i.val
def pal : Paint F := fun x y => qr (x-y)
def link (i j : Option F) (same : Bool) : Bool :=
  match i,j with
  | none, none => false
  | none, some _ | some _, none => same
  | some x, some y => x != y && (pal x y == same)
def mat : Paint W := fun x y => link x.1 y.1 (x.2 == y.2)
def root : W := (some 0,false)
def other (a b : Bool) : W := (some (if a then 1 else 2),b)

/-- Vertex numbers and the rows of both colour classes. -/
def num (x : W) : ℕ := (match x.1 with | none => 101 | some i => i.val) + (if x.2 then 102 else 0)
def rot (m x : ℕ) : ℕ := ((m <<< x) ||| (m >>> (101-x))) &&& (2^101-1)
def row (c : Bool) (n : ℕ) : ℕ :=
  let x := n % 102
  let i := 102*(n/102)
  let j := 102 - i
  match c with
  | true => if x == 101 then (2^101-1) <<< i else ((rot sq x ||| 2^101) <<< i) ||| (rot nsq x <<< j)
  | false => if x == 101 then (2^102-1) <<< j else (rot nsq x <<< i) ||| ((rot sq x ||| 2^101 ||| 2^x) <<< j)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Every edge is recorded in the row of its colour. -/
abbrev Rec (u v : W) := (row (mat u v) (num u)).testBit (num v) = true
theorem row00 : ∀ x y : F, x ≠ y → Rec (some x,false) (some y,false) := by decide +kernel
theorem row01 : ∀ x y : F, Rec (some x,false) (some y,true) := by decide +kernel
theorem row10 : ∀ x y : F, Rec (some x,true) (some y,false) := by decide +kernel
theorem row11 : ∀ x y : F, x ≠ y → Rec (some x,true) (some y,true) := by decide +kernel
theorem rowl : ∀ (i j : Bool) (y : F), Rec (none,i) (some y,j) ∧ Rec (some y,j) (none,i) := by decide +kernel
theorem rown : Rec (none,false) (none,true) ∧ Rec (none,true) (none,false) := by decide +kernel

theorem rows : ∀ u v : W, u ≠ v → Rec u v := by
  rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ ne
  · cases i <;> cases j
    · exact (ne rfl).elim
    · exact rown.1
    · exact rown.2
    · exact (ne rfl).elim
  · exact (rowl i j y).1
  · exact (rowl j i x).2
  · cases i <;> cases j
    · exact row00 x y (fun e => ne (by rw [e]))
    · exact row01 x y
    · exact row10 x y
    · exact row11 x y (fun e => ne (by rw [e]))

theorem num_inj : Function.Injective num := by
  rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ e
  · cases i <;> cases j <;> simp [num] at e ⊢
  · have := y.isLt; cases i <;> cases j <;> simp [num] at e ⊢ <;> omega
  · have := x.isLt; cases i <;> cases j <;> simp [num] at e ⊢ <;> omega
  · have := x.isLt; have := y.isLt
    cases i <;> cases j <;> simp [num] at e ⊢ <;> first | (exact Fin.ext (by omega)) | omega

/-- No K_5 of colour c in the common c-neighbourhood of vertices 0 and u. -/
abbrev Pair (c : Bool) (u : ℕ) := Bit.srch (row c) 5 (row c 0 &&& row c u) = true
theorem edge00 : Pair false 2 := by decide +kernel
theorem edge01 : Pair true 104 := by decide +kernel
theorem edge10 : Pair true 1 := by decide +kernel
theorem edge11 : Pair false 103 := by decide +kernel
theorem edges (a b : Bool) : Bit.srch (row (mat root (other a b))) 5
    (row (mat root (other a b)) (num root) &&& row (mat root (other a b)) (num (other a b))) = true := by
  cases a <;> cases b
  · exact edge00
  · exact edge01
  · exact edge10
  · exact edge11

theorem rooted_pair {c : Bool} {Q : Finset W} (q : Clique mat c Q)
    {a b : Bool} (r : root ∈ Q) (s : other a b ∈ Q) : Q.card < 7 := by
  have diff : other a b ≠ root := by cases a <;> cases b <;> decide
  have col := q _ r _ s diff.symm
  have test := edges a b
  rw [col] at test
  have ok := Bit.srch_ok 5 _ test (((Q.erase root).erase (other a b)).map ⟨num,num_inj⟩)
    (fun x hx => by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨n2,h2⟩ := mem_erase.mp hu
      obtain ⟨n1,h1⟩ := mem_erase.mp h2
      have e1 := rows root u n1.symm
      have e2 := rows (other a b) u n2.symm
      rw [Rec,q _ r _ h1 n1.symm] at e1
      rw [Rec,q _ s _ h1 n2.symm] at e2
      change Nat.testBit _ (num u) = true
      rw [Nat.testBit_and,e1,e2]
      rfl)
    (fun x hx y hy ne => by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      have d : u ≠ v := fun e => ne (congrArg _ e)
      have e := rows u v d
      rwa [Rec,q _ (mem_of_mem_erase (mem_of_mem_erase hu)) _ (mem_of_mem_erase (mem_of_mem_erase hv)) d] at e)
  rw [card_map,card_erase_of_mem (mem_erase.mpr ⟨diff,s⟩),card_erase_of_mem r] at ok
  omega

/- An edge can be moved to one of four standard edges by translations and by multiplication with squares. -/
theorem pal_sym : Symmetric pal := by unfold Symmetric; decide +kernel
theorem norm_scale : ∀ d : F, d ≠ 0 → ∃ a : F, a ≠ 0 ∧ qr a = true ∧ (a*d=1 ∨ a*d=2) := by decide +kernel
theorem qmul : ∀ a d : F, a ≠ 0 → qr a = true → qr (a*d) = qr d ∧ (a*d = 0 → d = 0) := by decide +kernel

theorem mat_sym : Symmetric mat := by
  rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩
  · rfl
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> rfl
  · have be : (x != y) = (y != x) := Bool.eq_iff_iff.mpr (by simp [ne_comm])
    have e : (i == j) = (j == i) := by cases i <;> cases j <;> rfl
    simp only [mat,link,be,pal_sym x y,e]

def tr (b a : F) (u : F) := a * (u-b)
def mv (b a : F) (i : Bool) (x : W) : W := (x.1.map (tr b a),x.2 ^^ i)

theorem tr_inj {a b : F} (ne : a ≠ 0) (sq : qr a = true) : Function.Injective (tr b a) := by
  intro u v e
  have eq : a*(u-v) = 0 := by
    have rw1 : u - v = u - b - (v - b) := by simp
    rw [rw1,mul_sub,sub_eq_zero]
    exact e
  exact sub_eq_zero.mp ((qmul _ _ ne sq).2 eq)

theorem tr_pal {a b : F} (ne : a ≠ 0) (sq : qr a = true) (x y : F) :
    pal (tr b a x) (tr b a y) = pal x y := by
  unfold pal tr
  rw [← mul_sub,sub_sub_sub_cancel_right]
  exact (qmul a _ ne sq).1

theorem mv_inj {a b : F} {i : Bool} (ne : a ≠ 0) (sq : qr a = true) :
    Function.Injective (mv b a i) := by
  have tj : Function.Injective (tr b a) := tr_inj ne sq
  have xo : Function.Injective (fun j : Bool => j ^^ i) := by cases i <;> decide +kernel
  rintro ⟨(_|x),j⟩ ⟨(_|y),l⟩ e <;> simp [mv,tj.eq_iff,xo.eq_iff] at e ⊢
  · exact e
  · exact e

theorem mv_ok {a b : F} {i : Bool} (ne : a ≠ 0) (sq : qr a = true) :
    ∀ x y, mat (mv b a i x) (mv b a i y) = mat x y := by
  have tj : Function.Injective (tr b a) := tr_inj ne sq
  have xo : ∀ j l : Bool, ((j ^^ i) == (l ^^ i)) = (j == l) := by cases i <;> decide +kernel
  rintro ⟨(_|x),j⟩ ⟨(_|y),l⟩ <;>
    apply Bool.eq_iff_iff.mpr <;> simp [mat,mv,link,xo,tr_pal ne sq,tj.eq_iff]

theorem two_keys {Q : Finset W} (h : 4 < Q.card) :
    ∃ x y : F, ∃ i j : Bool, (some x,i) ∈ Q ∧ (some y,j) ∈ Q ∧ x ≠ y := by
  by_contra! no
  have unique : ∃ z : F, ∀ x i, (some x,i) ∈ Q → x=z := by
    by_cases p : ∃ y j, (some y,j) ∈ Q
    · obtain ⟨y,j,hj⟩ := p
      exact ⟨y,fun x i hx => no x y i j hx hj⟩
    · exact ⟨0,fun x i hx => (p ⟨x,i,hx⟩).elim⟩
  obtain ⟨z,hz⟩ := unique
  let U : Finset (Option F) := {none,some z}
  have small : Q ⊆ U ×ˢ (univ : Finset Bool) := by
    rintro ⟨(_|x),i⟩ g
    · simp [U]
    · simp [U,hz _ _ g]
  have bound := card_le_card small
  simp [U] at bound
  omega

theorem mat_free : Free mat (orders 7 7) := by
  intro c Q h
  suffices Q.card < 7 by cases c <;> exact this
  by_contra! big
  obtain ⟨x,y,i,j,hx,hy,diff⟩ := two_keys (Q := Q) (by omega)
  obtain ⟨a,ne,sq,alt⟩ := norm_scale (y-x) (sub_ne_zero.mpr diff.symm)
  let e : W ↪ W := ⟨mv x a i,mv_inj ne sq⟩
  have q : Clique mat c (Q.map e) := by
    intro u hu v hv d
    obtain ⟨u,hu1,rfl⟩ := mem_map.mp hu
    obtain ⟨v,hv1,rfl⟩ := mem_map.mp hv
    exact (mv_ok ne sq (b := x) (i := i) u v).trans (h _ hu1 _ hv1 (fun eq => d (congrArg e eq)))
  have r : root ∈ Q.map e := by
    exact mem_map.mpr ⟨_,hx,by simp [root,e,mv,tr]⟩
  have ex : ∃ b : Bool, other b (j ^^ i) ∈ Q.map e := by
    rcases alt with t|t
    · exact ⟨true,mem_map.mpr ⟨_,hy,by simp [other,e,mv,tr,t]⟩⟩
    · exact ⟨false,mem_map.mpr ⟨_,hy,by simp [other,e,mv,tr,t]⟩⟩
  obtain ⟨b,s⟩ := ex
  have ok := rooted_pair q r s
  rw [card_map] at ok
  omega

/-- The vertex with number i. -/
def dec (i : ℕ) : W := (if i % 102 = 101 then none else some (Fin.ofNat 101 (i % 102)),Nat.ble 102 i)

theorem num_dec : ∀ i : Fin 204, num (dec i.val) = i.val := by decide +kernel

/-- M(101) on the numbers 0 to 203. -/
def seed204 : Paint (Fin 204) := fun x y => mat (dec x.val) (dec y.val)

theorem seed204_sym : Symmetric seed204 := fun _ _ => mat_sym _ _

theorem seed204_free : Free seed204 (orders 7 7) := by
  intro c Q q
  have inj : Function.Injective (fun i : Fin 204 => dec i.val) := by
    intro x y e
    have h := congrArg num e
    dsimp only at h
    rw [num_dec,num_dec] at h
    exact Fin.ext h
  let e : Fin 204 ↪ W := ⟨_,inj⟩
  rw [← card_map e]
  apply mat_free c
  intro u hu v hv d
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  exact q x hx y hy (fun h => d (congrArg e h))

/-- Kinds 1 to 4: four blue K_6. -/
def kind204 (v : ℕ) : Kind :=
  if [0,2,10,12,44,182].contains v then 1 else if [1,3,11,13,45,183].contains v then 2 else
  if [4,6,14,16,48,186].contains v then 3 else if [5,7,15,17,49,187].contains v then 4 else 0

theorem suitable204 : Suitable seed204 (fun v => kind204 v.val) := by
  have h : ∀ x y : Fin 204, allowed (kind204 x.val) (kind204 y.val) = true ∨ x = y ∨ seed204 x y = false := by
    decide +kernel
  intro x y ne e
  rcases h x y with a|a|a
  · exact a
  · exact (ne a).elim
  · rw [e] at a; cases a

end RamseyRecords
