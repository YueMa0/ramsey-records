/-
From the thinned double lift on `Fin n × ...` to a graph on the numbers `0, ..., 36 n - 1`, and the lower bound.
-/
module

public import Row9.Red
public import RamseyIncrement.RamseyNumber

@[expose] public section
namespace Row9

open Finset

variable {n : ℕ}

instance (D : Drawing n) : DecidableRel (lift D).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The number `36 x + 18 s + 6 i + 3 t + c` belongs to the point `(x, ((s, i), (t, c)))`. -/
def dec (u : Fin (36 * n)) : Pt n :=
  (⟨u.val / 36, Nat.div_lt_of_lt_mul u.isLt⟩,
    ((u.val / 18 % 2 == 1, ⟨u.val / 6 % 3, Nat.mod_lt _ (by decide)⟩),
      (u.val / 3 % 2 == 1, ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩)))

theorem dec_inj : Function.Injective (dec (n := n)) := by
  intro u v h
  simp only [dec, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have two : ∀ a b : ℕ, (a % 2 == 1) = (b % 2 == 1) → a % 2 = b % 2 := fun a b h => by
    have h : a % 2 = 1 ↔ b % 2 = 1 := by simpa using Bool.eq_iff_iff.mp h
    omega
  have h2 := two _ _ h2
  have h4 := two _ _ h4
  apply Fin.ext
  omega

/-- The blue graph on the numbers `0, ..., 36 n - 1`. -/
def graph (D : Drawing n) : SimpleGraph (Fin (36 * n)) := (lift D).comap dec

instance (D : Drawing n) : DecidableRel (graph D).Adj := fun u v =>
  inferInstanceAs (Decidable ((lift D).Adj (dec u) (dec v)))

theorem graph_free {D : Drawing n} {k : ℕ} (h : (lift D).CliqueFree k) : (graph D).CliqueFree k := by
  intro K hK
  obtain ⟨hcl, hc⟩ := (SimpleGraph.isNClique_iff _).mp hK
  refine h (K.image dec) ((SimpleGraph.isNClique_iff _).mpr ⟨?_, by rw [card_image_of_injective _ dec_inj, hc]⟩)
  intro a ha b hb ne
  obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp ha)
  obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hb)
  exact hcl hu hv fun e => ne (by rw [e])

theorem graph_compl_free {D : Drawing n} {k : ℕ} (h : (lift D)ᶜ.CliqueFree k) : (graph D)ᶜ.CliqueFree k := by
  intro K hK
  obtain ⟨hcl, hc⟩ := (SimpleGraph.isNClique_iff _).mp hK
  refine h (K.image dec) ((SimpleGraph.isNClique_iff _).mpr ⟨?_, by rw [card_image_of_injective _ dec_inj, hc]⟩)
  intro a ha b hb ne
  obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp ha)
  obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hb)
  exact (SimpleGraph.compl_adj _ _ _).mpr
    ⟨ne, ((SimpleGraph.compl_adj _ u v).mp (hcl hu hv fun e => ne (by rw [e]))).2⟩

/-- A drawing with `n` points, independent sets of at most `a ≥ 3` points, no triangle of thinned pairs, and no blue
clique of nine points in the thinned double lift gives a graph with `36 n` points. -/
theorem bound_graph (D : Drawing n) (a : ℕ) (ha : 3 ≤ a) (hi : D.IndepLe a) (ht : D.ThinFree)
    (hb : (lift D).CliqueFree 9) :
    ∃ G : SimpleGraph (Fin (36 * n)), G.CliqueFree 9 ∧ Gᶜ.CliqueFree (a + 7) :=
  ⟨graph D, graph_free hb, graph_compl_free (red_free D a ha hi ht)⟩

theorem bound (D : Drawing n) (a : ℕ) (ha : 3 ≤ a) (hi : D.IndepLe a) (ht : D.ThinFree)
    (hb : (lift D).CliqueFree 9) : 36 * n + 1 ≤ RamseyIncrement.ramseyNumber 9 (a + 7) :=
  RamseyIncrement.ramseyNumber_lower_bound (bound_graph D a ha hi ht hb)

end Row9
