/-
Four copies of a graph: a known step for Ramsey numbers.

X. Xu, Z. Xie, G. Exoo, S. P. Radziszowski, Constructive lower bounds on classical multicolor Ramsey numbers,
Electronic Journal of Combinatorics 11 (2004), #R35, prove R(2k-1, l) ≥ 4 R(k, l-1) - 3 for k ≥ 2 and l ≥ 5.
This file has a proof of this inequality (with k+1 and l+1 in place of k and l).
-/
module

public import RamseyIncrement.RamseyNumber

@[expose] public section
namespace Row9.Four

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Four copies `(u, s, t)` of every point `u`.  Copies of `u` and `v` are joined
* with the same `s` and the same `t`, if `u` and `v` are joined;
* with the same `s` and different `t`, if `u ≠ v`;
* with different `s`, if `u = v` or if `u` and `v` are joined. -/
def four (G : SimpleGraph V) : SimpleGraph (V × Bool × Bool) where
  Adj p q := (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧ G.Adj p.1 q.1) ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 ∧ p.1 ≠ q.1) ∨
    (p.2.1 ≠ q.2.1 ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1))
  symm := by
    constructor
    rintro p q (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.imp Eq.symm fun h => h.symm⟩)
  loopless := by
    refine ⟨fun p h => ?_⟩
    rcases h with h | h | h
    · exact h.2.2.ne rfl
    · exact h.2.1 rfl
    · exact h.1 rfl

theorem card_le_of_clique {k : ℕ} (h : G.CliqueFree (k + 1)) {C : Finset V}
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) : C.card ≤ k := by
  by_contra hc
  exact h.mono (by omega : k + 1 ≤ C.card) C ((SimpleGraph.isNClique_iff _).mpr ⟨fun u hu v hv ne => hC u hu v hv ne, rfl⟩)

/-- A clique of the four copies has at most twice as many points as a clique of the graph: it is the disjoint union of
two parts whose base points are pairwise different and joined. -/
theorem four_free {k : ℕ} (h : G.CliqueFree (k + 1)) : (four G).CliqueFree (2 * k + 1) := by
  classical
  intro K hK
  obtain ⟨hcl, hc⟩ := (SimpleGraph.isNClique_iff _).mp hK
  have adj : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → (four G).Adj p q := fun p hp q hq ne => hcl hp hq ne
  -- different `s`
  have a1 : ∀ p ∈ K, ∀ q ∈ K, p.2.1 ≠ q.2.1 → p.1 = q.1 ∨ G.Adj p.1 q.1 := fun p hp q hq ne => by
    rcases adj p hp q hq (fun e => ne (by rw [e])) with h | h | h
    · exact absurd h.1 ne
    · exact absurd h.1 ne
    · exact h.2
  -- the same `s` and the same base point
  have a2 : ∀ p ∈ K, ∀ q ∈ K, p.2.1 = q.2.1 → p.1 = q.1 → p = q := fun p hp q hq hs hu => by
    by_contra ne
    rcases adj p hp q hq ne with h | h | h
    · exact (hu ▸ h.2.2).ne rfl
    · exact h.2.2 hu
    · exact h.1 hs
  -- the same `t`
  have a3 : ∀ p ∈ K, ∀ q ∈ K, p.2.2 = q.2.2 → p.1 = q.1 ∨ G.Adj p.1 q.1 := fun p hp q hq ht => by
    by_cases e : p = q
    · exact Or.inl (by rw [e])
    rcases adj p hp q hq e with h | h | h
    · exact Or.inr h.2.2
    · exact absurd ht h.2.1
    · exact h.2
  -- base points with two copies; they are joined to all others
  let two : V → Prop := fun u => ∃ p ∈ K, ∃ q ∈ K, p.1 = u ∧ q.1 = u ∧ p.2.1 ≠ q.2.1
  have a4 : ∀ u, two u → ∀ r ∈ K, u = r.1 ∨ G.Adj u r.1 := by
    rintro u ⟨p, hp, q, hq, hpu, hqu, ne⟩ r hr
    by_cases e : p.2.1 = r.2.1
    · have := a1 q hq r hr (fun e' => ne (e.trans e'.symm)); rwa [hqu] at this
    · have := a1 p hp r hr e; rwa [hpu] at this
  let part : V × Bool × Bool → Bool := fun p => if two p.1 then p.2.1 else p.2.2
  have inj : ∀ p ∈ K, ∀ q ∈ K, part p = part q → p.1 = q.1 → p = q := fun p hp q hq hb hu => by
    refine a2 p hp q hq ?_ hu
    by_contra ne
    have t : two p.1 := ⟨p, hp, q, hq, rfl, hu.symm, ne⟩
    have t' : two q.1 := hu ▸ t
    simp only [part, if_pos t, if_pos t'] at hb
    exact ne hb
  have le : ∀ b, (K.filter (fun p => part p = b)).card ≤ k := fun b => by
    rw [← card_image_of_injOn (f := Prod.fst) (s := K.filter (fun p => part p = b))]
    · refine card_le_of_clique h ?_
      intro u hu v hv ne
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
      obtain ⟨hp, hpb⟩ := mem_filter.mp hp
      obtain ⟨hq, hqb⟩ := mem_filter.mp hq
      by_cases tp : two p.1
      · exact (a4 _ tp q hq).resolve_left ne
      by_cases tq : two q.1
      · exact ((a4 _ tq p hp).resolve_left ne.symm).symm
      simp only [part, if_neg tp] at hpb
      simp only [part, if_neg tq] at hqb
      exact (a3 p hp q hq (hpb.trans hqb.symm)).resolve_left ne
    · intro p hp q hq e
      obtain ⟨hp, hpb⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hq, hqb⟩ := mem_filter.mp (mem_coe.mp hq)
      exact inj p hp q hq (hpb.trans hqb.symm) e
  have sum := card_filter_add_card_filter_not (s := K) (fun p => part p = true)
  have l1 := le true
  have l2 := le false
  simp only [Bool.not_eq_true] at sum
  omega

/-- An independent set of the four copies has at most one point more than an independent set of the graph, or at most
four points. -/
theorem four_compl_free {l : ℕ} (hl : 4 ≤ l) (h : Gᶜ.CliqueFree l) : (four G)ᶜ.CliqueFree (l + 1) := by
  classical
  intro I hI
  obtain ⟨hcl, hc⟩ := (SimpleGraph.isNClique_iff _).mp hI
  have non : ∀ p ∈ I, ∀ q ∈ I, ¬ (four G).Adj p q := fun p hp q hq a =>
    ((SimpleGraph.compl_adj _ p q).mp (hcl hp hq a.ne)).2 a
  -- different `s`
  have b1 : ∀ p ∈ I, ∀ q ∈ I, p.2.1 ≠ q.2.1 → p.1 ≠ q.1 := fun p hp q hq ne e =>
    non p hp q hq (Or.inr (Or.inr ⟨ne, Or.inl e⟩))
  -- the same `s` and different `t`
  have b2 : ∀ p ∈ I, ∀ q ∈ I, p.2.1 = q.2.1 → p.2.2 ≠ q.2.2 → p.1 = q.1 := fun p hp q hq e ne => by
    by_contra hu
    exact non p hp q hq (Or.inr (Or.inl ⟨e, ne, hu⟩))
  have b3 : ∀ p ∈ I, ∀ q ∈ I, ¬ G.Adj p.1 q.1 := fun p hp q hq a => by
    by_cases hs : p.2.1 = q.2.1
    · by_cases ht : p.2.2 = q.2.2
      · exact non p hp q hq (Or.inl ⟨hs, ht, a⟩)
      · exact a.ne (b2 p hp q hq hs ht)
    · exact non p hp q hq (Or.inr (Or.inr ⟨hs, Or.inr a⟩))
  let S : Bool → Finset (V × Bool × Bool) := fun s => I.filter (fun p => p.2.1 = s)
  let U : Bool → Finset V := fun s => (S s).image Prod.fst
  have base : (U true).card + (U false).card ≤ l - 1 := by
    rw [← card_union_of_disjoint]
    · refine card_le_of_clique (G := Gᶜ) (by rwa [show l - 1 + 1 = l by omega]) ?_
      have : ∀ w ∈ U true ∪ U false, ∃ p ∈ I, p.1 = w := by
        intro w hw
        rcases mem_union.mp hw with hw | hw <;>
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
          exact ⟨p, (mem_filter.mp hp).1, rfl⟩
      intro u hu v hv ne
      obtain ⟨p, hp, rfl⟩ := this u hu
      obtain ⟨q, hq, rfl⟩ := this v hv
      exact (SimpleGraph.compl_adj _ _ _).mpr ⟨ne, b3 p hp q hq⟩
    · refine disjoint_left.mpr fun u hu hv => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨q, hq, e⟩ := mem_image.mp hv
      obtain ⟨hp, hps⟩ := mem_filter.mp hp
      obtain ⟨hq, hqs⟩ := mem_filter.mp hq
      exact b1 p hp q hq (by rw [hps, hqs]; decide) e.symm
  have side : ∀ s, (S s).card ≤ (U s).card ∨ ((S s).card ≤ 2 ∧ 1 ≤ (U s).card) := by
    intro s
    by_cases inj : ∀ p ∈ S s, ∀ q ∈ S s, p.1 = q.1 → p = q
    · exact Or.inl (card_image_of_injOn (f := Prod.fst) fun p hp q hq e => inj p hp q hq e).ge
    · right
      push Not at inj
      obtain ⟨p, hp, q, hq, e, ne⟩ := inj
      obtain ⟨hpI, hps⟩ := mem_filter.mp hp
      obtain ⟨hqI, hqs⟩ := mem_filter.mp hq
      have ht : p.2.2 ≠ q.2.2 := fun ht => ne (Prod.ext e (Prod.ext (hps.trans hqs.symm) ht))
      refine ⟨?_, card_pos.mpr ⟨p.1, mem_image_of_mem _ hp⟩⟩
      have sub : S s ⊆ {(p.1, s, true), (p.1, s, false)} := by
        intro r hr
        obtain ⟨hrI, hrs⟩ := mem_filter.mp hr
        have hu : p.1 = r.1 := by
          by_cases h' : p.2.2 = r.2.2
          · exact e.trans (b2 q hqI r hrI (hqs.trans hrs.symm) fun e' => ht (h'.trans e'.symm))
          · exact b2 p hpI r hrI (hps.trans hrs.symm) h'
        obtain ⟨r1, r2, r3⟩ := r
        simp only at hu hrs
        subst hu hrs
        cases r3 <;> simp
      exact (card_le_card sub).trans card_le_two
  have sum := card_filter_add_card_filter_not (s := I) (fun p => p.2.1 = true)
  simp only [Bool.not_eq_true] at sum
  have h1 := side true
  have h2 := side false
  simp only [S] at h1 h2
  omega

/-- From a graph with `N` points to a graph with `4 N` points. -/
theorem four_step {N k l : ℕ} (hl : 4 ≤ l) (h : ∃ G : SimpleGraph (Fin N), G.CliqueFree (k + 1) ∧ Gᶜ.CliqueFree l) :
    ∃ H : SimpleGraph (Fin (4 * N)), H.CliqueFree (2 * k + 1) ∧ Hᶜ.CliqueFree (l + 1) := by
  obtain ⟨G, h1, h2⟩ := h
  exact ⟨_, RamseyIncrement.IsRamseyFree.overFin (G := four G) ⟨four_free h1, four_compl_free hl h2⟩
    (by simp [Fintype.card_prod]; ring)⟩

/-- **R(2k-1, l) ≥ 4 R(k, l-1) - 3** (Xu, Xie, Exoo, Radziszowski 2004), with `k + 1` and `l + 1` in place of `k` and `l`. -/
theorem ramsey_four {k l : ℕ} (hl : 4 ≤ l) :
    4 * RamseyIncrement.ramseyNumber (k + 1) l ≤ RamseyIncrement.ramseyNumber (2 * k + 1) (l + 1) + 3 := by
  by_cases h0 : RamseyIncrement.ramseyNumber (k + 1) l = 0
  · omega
  have := RamseyIncrement.ramseyNumber_lower_bound
    (four_step hl (RamseyIncrement.critical_coloring (k + 1) l (by omega)))
  omega

end Row9.Four
