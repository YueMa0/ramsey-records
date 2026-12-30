/-
R(12,13) ≥ 1707: the projection argument.
-/
module

public import R1213.Graph
public import R1213.RedSearch
public import R1213.BlueSearch

@[expose] public section

/-!
# No red `K₁₂` and no blue `K₁₃`

Let `c` be a colour and let `loss c` be `1` for red and `2` for blue.  Let `Q` be a clique of colour
`c` with `11 + loss c` vertices, and let `K` be its part in the core.

* If `K` contains a vertex that is constant in the other colour, then all of `Q` lies in the core,
  and the searches in `RedSearch.lean` and `BlueSearch.lean` exclude it.
* Otherwise `cover` gives `S ⊆ K` with `|S| ≥ |K| - loss c` and no items.  So the vertices of `S`
  copy distinct sigma vertices, and these form a `c`-clique `T` of `M(797)`.  Each vertex of `Q`
  outside the core has colour `c` towards each of them, because a copy has the colours of the vertex
  that it copies.  So `T` and the part of `Q` outside the core form a `c`-clique of `M(797)` with at
  least `11` vertices, which `mathon_isRamseyFree` excludes.

Only this last step uses anything about `M(797)` beyond the 30 sigma vertices.
-/

namespace RamseyIncrement
namespace R1213

open R1212 SimpleGraph Search

/-- `G` for red (`true`), `Gᶜ` for blue (`false`). -/
def colG {V : Type*} : Bool → SimpleGraph V → SimpleGraph V
  | true, G => G
  | false, G => Gᶜ

theorem colG_adj {V : Type*} (c : Bool) (G : SimpleGraph V) (x y : V) :
    (colG c G).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ c = true) := by
  cases c
  · show Gᶜ.Adj x y ↔ _
    rw [compl_adj]
    simp
  · show G.Adj x y ↔ _
    exact ⟨fun h ↦ ⟨G.ne_of_adj h, iff_of_true h rfl⟩, fun h ↦ h.2.2 rfl⟩

theorem mathon_colG_cliqueFree (c : Bool) : (colG c mathon).CliqueFree 11 := by
  have h := mathon_isRamseyFree paley_cliqueFree
  cases c
  · exact h.2
  · exact h.1

/-- The two searches: a `c`-clique of the core with a constant vertex of the other colour has at
most `10 + loss c` vertices. -/
theorem search_bound (c : Bool) {K : Finset ℕ} (hK : Clique 140 (adjP c) K)
    (h : ∃ j ∈ K, vt j = constCode !c) : K.card ≤ 10 + loss c := by
  have h' : ∃ j ∈ K, mem (cst !c) j = true := by
    obtain ⟨j, hj, hjc⟩ := h
    exact ⟨j, hj, by rw [cst_spec _ j (hK.lt j hj), hjc, beq_self_eq_true]⟩
  cases c
  · exact blue_search hK h'
  · exact red_search hK h'

/-- **No `c`-clique with `11 + loss c` vertices.** -/
theorem colG_cliqueFree (c : Bool) : (colG c graph).CliqueFree (11 + loss c) := by
  classical
  intro Q hQ
  have hadj : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (graph.Adj x y ↔ c = true) := fun x hx y hy hxy ↦
    ((colG_adj c graph x y).1 (hQ.isClique hx hy hxy)).2
  -- the part `Qo` of `Q` outside the core and the part `Qc` in the core
  obtain ⟨Qo, hQo⟩ : ∃ Qo : Finset (Fin 1706), Qo = Q.filter (fun x ↦ x.val < 1566) := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc : Finset (Fin 1706), Qc = Q.filter (fun x ↦ ¬x.val < 1566) := ⟨_, rfl⟩
  have memQo : ∀ x, x ∈ Qo ↔ x ∈ Q ∧ x.val < 1566 := fun x ↦ by rw [hQo, Finset.mem_filter]
  have memQc : ∀ x, x ∈ Qc ↔ x ∈ Q ∧ ¬x.val < 1566 := fun x ↦ by rw [hQc, Finset.mem_filter]
  have hsplit : Qo.card + Qc.card = 11 + loss c := by
    rw [hQo, hQc, Finset.card_filter_add_card_filter_not, hQ.card_eq]
  have hout : ∀ x ∈ Q, ¬x.val < 1566 → ∀ y ∈ Q, y.val < 1566 → (graph.Adj x y ↔ c = true) :=
    fun x hx hx' y hy hy' ↦ hadj x hx y hy (fun h ↦ hx' (h ▸ hy'))
  -- the core positions `K` of `Q`
  obtain ⟨K, hK⟩ : ∃ K : Finset ℕ, K = Qc.image pos := ⟨_, rfl⟩
  have memK : ∀ j ∈ K, ∃ x ∈ Q, ¬x.val < 1566 ∧ pos x = j := by
    intro j hj
    rw [hK, Finset.mem_image] at hj
    obtain ⟨x, hx, hxj⟩ := hj
    exact ⟨x, ((memQc x).1 hx).1, ((memQc x).1 hx).2, hxj⟩
  have hKcard : K.card = Qc.card := by
    rw [hK]
    exact Finset.card_image_of_injOn fun x hx y hy h ↦
      pos_inj ((memQc x).1 hx).2 ((memQc y).1 hy).2 h
  have hKclique : Clique 140 (adjP c) K := by
    refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨x, -, -, rfl⟩ := memK j hj
      exact pos_lt x
    · obtain ⟨x, hx, hx', rfl⟩ := memK i hi
      obtain ⟨y, hy, hy', rfl⟩ := memK j hj
      have hxy : x ≠ y := fun h ↦ hij (by rw [h])
      have h1 := hadj x hx y hy hxy
      rw [adj_core hx' hy' hxy, ← Bool.eq_iff_iff] at h1
      show (pos x != pos y && (rowR (pos x)).testBit (pos y) == c) = true
      rw [h1, beq_self_eq_true, Bool.and_true]
      exact bne_iff_ne.2 hij
  by_cases hA : ∃ j ∈ K, vt j = constCode !c
  · -- a constant vertex of the other colour: `Q` lies in the core
    have hQo0 : Qo = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨j, hj, hjc⟩ := hA
      obtain ⟨x, hx, hx', rfl⟩ := memK j hj
      have h1 := hout x hx hx' y ((memQo y).1 hy).1 ((memQo y).1 hy).2
      rw [adj_const hx' ((memQo y).1 hy).2 (!c) hjc] at h1
      cases c <;> simp at h1
    rw [hQo0, Finset.card_empty] at hsplit
    have := search_bound c hKclique hA
    omega
  push Not at hA
  obtain ⟨S, hSK, hScard, hSitem⟩ := cover hKclique
  have hS140 : ∀ j ∈ S, j < 140 := fun j hj ↦ hKclique.lt j (hSK hj)
  -- every vertex of `S` copies a sigma vertex
  have hScopy : ∀ j ∈ S, vt j < 30 := by
    intro j hj
    have h1 : vt j ≠ constCode c := fun h ↦ hSitem j hj j hj
      ⟨hS140 j hj, hS140 j hj, by rw [itemB_self, h, beq_self_eq_true]⟩
    have h2 := hA j (hSK hj)
    have h3 := vt_lt j (hS140 j hj)
    cases c <;> simp only [constCode, Bool.not_true, Bool.not_false] at h1 h2 <;> omega
  -- two vertices of `S` copy distinct sigma vertices that are joined in colour `c`
  have hSpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      vt i ≠ vt j ∧ (mathon.Adj (sigV (vt i)) (sigV (vt j)) ↔ c = true) := by
    intro i hi j hj hij
    have hcl : adjB c i j = true := hKclique.adj i (hSK hi) j (hSK hj) hij
    have hsig : sigB c (vt i) (vt j) = true := by
      by_contra h
      refine hSitem i hi j hj ⟨hS140 i hi, hS140 j hj, ?_⟩
      rw [itemB_ne c hij, decide_eq_true (hScopy i hi), decide_eq_true (hScopy j hj), hcl,
        Bool.eq_false_iff.2 h]
      rfl
    rw [sigB, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hsig
    refine ⟨hsig.1, ?_⟩
    rw [← sigR_adj (hScopy i hi) (hScopy j hj), hsig.2]
  -- `T`: those sigma vertices; `U`: the vertices of `M(797)` in `Qo`
  obtain ⟨T, hT⟩ : ∃ T : Finset MV, T = S.image (fun j ↦ sigV (vt j)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset MV, U = Qo.image toMV := ⟨_, rfl⟩
  have memT : ∀ a ∈ T, ∃ j ∈ S, sigV (vt j) = a := fun a ha ↦ by
    rwa [hT, Finset.mem_image] at ha
  have memU : ∀ u ∈ U, ∃ y ∈ Q, y.val < 1566 ∧ toMV y = u := by
    intro u hu
    rw [hU, Finset.mem_image] at hu
    obtain ⟨y, hy, hyu⟩ := hu
    exact ⟨y, ((memQo y).1 hy).1, ((memQo y).1 hy).2, hyu⟩
  have hTcard : T.card = S.card := by
    rw [hT]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    by_contra hne
    exact (hSpair i hi j hj hne).1 (sigV_inj (hScopy i hi) (hScopy j hj) hij)
  have hUcard : U.card = Qo.card := by
    rw [hU]
    exact Finset.card_image_of_injOn fun x hx y hy h ↦
      toMV_inj ((memQo x).1 hx).2 ((memQo y).1 hy).2 h
  have hdisj : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro a haT haU
    obtain ⟨j, hj, rfl⟩ := memT a haT
    obtain ⟨y, -, hy', hya⟩ := memU _ haU
    exact sigV_ne_toMV (hScopy j hj) hy' hya.symm
  have hTT : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → (colG c mathon).Adj a a' := by
    intro a ha a' ha' haa'
    obtain ⟨i, hi, rfl⟩ := memT a ha
    obtain ⟨j, hj, rfl⟩ := memT a' ha'
    rw [colG_adj]
    exact ⟨haa', (hSpair i hi j hj fun h ↦ haa' (by rw [h])).2⟩
  have hTU : ∀ a ∈ T, ∀ u ∈ U, (colG c mathon).Adj a u := by
    intro a ha u hu
    obtain ⟨j, hj, rfl⟩ := memT a ha
    obtain ⟨y, hy, hy', rfl⟩ := memU u hu
    obtain ⟨x, hx, hx', rfl⟩ := memK j (hSK hj)
    have h1 := hout x hx hx' y hy hy'
    rw [adj_copy hx' hy' (hScopy _ hj)] at h1
    rw [colG_adj]
    exact ⟨sigV_ne_toMV (hScopy _ hj) hy', h1⟩
  have hUU : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → (colG c mathon).Adj u u' := by
    intro u hu u' hu' huu'
    obtain ⟨x, hx, hx', rfl⟩ := memU u hu
    obtain ⟨y, hy, hy', rfl⟩ := memU u' hu'
    have h1 := hadj x hx y hy (fun h ↦ huu' (by rw [h]))
    rw [adj_out hx' hy'] at h1
    rw [colG_adj]
    exact ⟨huu', h1⟩
  -- together: a `c`-clique of `M(797)` with at least `11` vertices
  have hclique : (colG c mathon).IsClique ((T ∪ U : Finset MV) : Set MV) := by
    intro a ha a' ha' haa'
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha ha'
    rcases ha with ha | ha <;> rcases ha' with ha' | ha'
    · exact hTT a ha a' ha' haa'
    · exact hTU a ha a' ha'
    · exact (hTU a' ha' a ha).symm
    · exact hUU a ha a' ha' haa'
  have hcard : 11 ≤ (T ∪ U).card := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hUcard]
    omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hcard
  exact mathon_colG_cliqueFree c t ⟨hclique.subset (Finset.coe_subset.2 hts), htc⟩

/-- **The graph has no `K₁₂`, and its complement has no `K₁₃`.** -/
theorem graph_isRamseyFree : IsRamseyFree graph 12 13 :=
  ⟨colG_cliqueFree true, colG_cliqueFree false⟩

end R1213
end RamseyIncrement
