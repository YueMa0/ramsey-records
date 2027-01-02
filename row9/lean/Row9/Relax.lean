/-
A blue nine-clique of the thinned double lift gives nine base points `x 0 ≤ ... ≤ x 8` and nine relaxed labels such
that two places are joined in the drawing or the label of the later one goes up in one index.
-/
module

public import Row9.Undouble

@[expose] public section
namespace Row9.Blue

/-- the part of `K` over the base point `x` -/
def fib {n : ℕ} (K : Finset (Pt n)) (x : Fin n) : Finset Two := Finset.univ.filter fun p => (x, p) ∈ K

theorem mem_fib {n : ℕ} {K : Finset (Pt n)} {x : Fin n} {p : Two} : p ∈ fib K x ↔ (x, p) ∈ K := by simp [fib]

theorem card_fib {n : ℕ} (K : Finset (Pt n)) : ∑ x, (fib K x).card = K.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun p _ => (x, p)) (fun p hp => ?_) (fun p _ q _ h => (Prod.ext_iff.mp h).2) fun q hq => ?_
  · exact Finset.mem_filter.mpr ⟨mem_fib.mp hp, rfl⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨q.2, mem_fib.mpr (by rw [← h2]; exact h1), by rw [← h2]⟩

theorem relaxed {n : ℕ} (D : Drawing n) (K : Finset (Pt n)) (hK : (lift D).IsNClique 9 K) :
    ∃ (x : Fin 9 → Fin n) (r : Fin 9 → Rl),
      (∀ j k, j < k → x j ≤ x k ∧ (D.adj (x j) (x k) = true ∨ Mr (r j) (r k))) ∧
      ((∀ j k, j < k → x j < x k) → ∃ p : Fin 9 → Two, (∀ j, rel (p j) = r j) ∧
        ∀ j k, j < k → BlueLt D (x j) (x k) (p j) (p k)) := by
  have adj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (lift D).Adj a b := fun a ha b hb ne =>
    hK.isClique (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) ne
  have lt : ∀ x p y q, (x, p) ∈ K → (y, q) ∈ K → x < y → BlueLt D x y p q := fun x p y q hp hq h => by
    rcases adj _ hp _ hq (fun e => h.ne (Prod.ext_iff.mp e).1) with h1 | h1 | h1
    · exact h1.2
    · exact (lt_asymm h h1.1).elim
    · exact (h.ne h1.1).elim
  have eq : ∀ x, ∀ p ∈ fib K x, ∀ q ∈ fib K x, p ≠ q → BlueEq p q := fun x p hp q hq ne => by
    rcases adj _ (mem_fib.mp hp) _ (mem_fib.mp hq) (fun e => ne (Prod.ext_iff.mp e).2) with h1 | h1 | h1
    · exact (lt_irrefl _ h1.1).elim
    · exact (lt_irrefl _ h1.1).elim
    · exact h1.2
  choose L len pw jst one using fun x => exists_list (fib K x) (eq x)
  set M : List (Fin n × Rl) := (List.finRange n).flatMap fun x => (L x).map fun r => (x, r) with hM
  have hlen : M.length = 9 := by
    rw [hM, List.length_flatMap, ← hK.card_eq, ← card_fib, Fin.sum_univ_def]
    congr 1
    exact List.map_congr_left fun x _ => by rw [List.length_map, len]
  have memM : ∀ a ∈ M, ∃ x, ∃ r ∈ L x, (x, r) = a := fun a ha => by
    rw [hM, List.mem_flatMap] at ha
    obtain ⟨x, _, hx⟩ := ha
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hx
    exact ⟨x, r, hr, e⟩
  have hpw : M.Pairwise fun a b => a.1 ≤ b.1 ∧ (D.adj a.1 b.1 = true ∨ Mr a.2 b.2) := by
    rw [hM, List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (pw x).imp fun h => ⟨le_rfl, Or.inr h⟩
    · refine (List.pairwise_lt_finRange n).imp fun {x y} h a ha b hb => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
      refine ⟨h.le, ?_⟩
      by_cases e : D.adj x y = true
      · exact Or.inl e
      · refine Or.inr (cross (jst x r hr) (jst y r' hr') fun p hp q hq => ?_)
        rcases lt x p y q (mem_fib.mp hp) (mem_fib.mp hq) h with h1 | h1 | h1 | h1
        · exact (e h1).elim
        · exact Or.inl h1.1
        · exact Or.inr h1.2
        · exact Or.inl h1.1
  rw [List.pairwise_iff_getElem] at hpw
  refine ⟨fun j => (M[j.val]'(by rw [hlen]; exact j.isLt)).1, fun j => (M[j.val]'(by rw [hlen]; exact j.isLt)).2,
    fun j k h => hpw j k _ _ h, fun hs => ?_⟩
  -- different base points: every fibre has at most one point
  have nd : (M.map Prod.fst).Nodup := by
    have : M.Pairwise fun a b => a.1 < b.1 := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj h
      exact hs ⟨i, by omega⟩ ⟨j, by omega⟩ h
    exact (List.pairwise_map.mpr this).imp fun h => h.ne
  have small : ∀ x, (fib K x).card ≤ 1 := fun x => by
    rw [hM, List.map_flatMap, List.nodup_flatMap] at nd
    have := nd.1 x (List.mem_finRange x)
    rw [List.map_map, show (Prod.fst ∘ fun r : Rl => (x, r)) = fun _ => x from rfl, List.map_const',
      List.nodup_replicate, len] at this
    exact this
  have pt : ∀ j : Fin 9, ∃ p, ((M[j.val]'(by rw [hlen]; exact j.isLt)).1, p) ∈ K ∧
      rel p = (M[j.val]'(by rw [hlen]; exact j.isLt)).2 := fun j => by
    obtain ⟨x, r, hr, e⟩ := memM _ (List.getElem_mem (l := M) (n := j.val) (by rw [hlen]; exact j.isLt))
    have h1 : (fib K x).card = 1 := by
      have := List.length_pos_of_mem hr
      have := small x
      rw [len] at *; omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [one x p hp, List.mem_singleton] at hr
    refine ⟨p, ?_, ?_⟩
    · rw [← e]; exact mem_fib.mp (by rw [hp]; exact Finset.mem_singleton_self p)
    · rw [← e, hr]
  choose p hp1 hp2 using pt
  exact ⟨p, hp2, fun j k h => lt _ _ _ _ (hp1 j) (hp1 k) (hs j k h)⟩

end Row9.Blue
