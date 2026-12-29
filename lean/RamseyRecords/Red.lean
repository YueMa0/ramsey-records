import RamseyRecords.Expand
namespace RamseyRecords
open Finset

variable {V : Type} [LinearOrder V] {H : Paint V} {f : V → Kind}
  {Q : Finset (V × Pos)}

/-- Points of a red clique outside two doubled labels: at most two. -/
theorem red_small (q : Clique (expand H f) true Q) (s : safe f Q)
    (good : Suitable H f) {x y : V} (hx : x ∈ Bl Q) (hy : y ∈ Bl Q)
    (lt : x < y) (big : 1 < (B Q x).card) (big' : 1 < (B Q y).card) :
    Q.card ≤ 6 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp big'
  have edge := red_base q x hx y hy lt.ne
  have tab := between q lt edge
  obtain ⟨bound,nonzero⟩ := common_bound _ _ (good x y lt.ne edge) a b (inside q x a ha b hb ab)
    c d (inside q y c hc d hd cd) (tab a ha c hc) (tab a ha d hd) (tab b hb c hc) (tab b hb d hd)
  let L := candidates (f x) (f y) a b c d
  let R := Q.filter fun z => z.1 ≠ x ∧ z.1 ≠ y
  let code : V × Pos → Code := fun z => (f z.1,z.2)
  have hit (z) (hz : z ∈ R) : code z ∈ L := by
    rcases z with ⟨u,v⟩
    obtain ⟨h,ux,uy⟩ := mem_filter.mp hz
    change u ≠ x at ux
    change u ≠ y at uy
    have uv : v ∈ B Q u := mem_bunch.mpr h
    have hu : u ∈ Bl Q := mem_image_of_mem Prod.fst h
    have valid' : valid (f u) v = true := s _ h
    apply List.mem_filter.mpr
    refine ⟨include_code _ _,?_⟩
    rcases lt_or_gt_of_ne ux with l|r
    · have l' := lt_trans l lt
      have toX := between q l (red_base q _ hu _ hx l.ne) v uv
      have toY := between q l' (red_base q _ hu _ hy l'.ne) v uv
      simp [code,testThird,valid',toX a ha,toX b hb,toY c hc,toY d hd]
    · have fromX := between q r (red_base q _ hx _ hu r.ne)
      rcases lt_or_gt_of_ne uy with l'|r'
      · have toY := between q l' (red_base q _ hu _ hy l'.ne) v uv
        simp [code,testThird,valid',fromX a ha v uv,fromX b hb v uv,toY c hc,toY d hd]
      · have fromY := between q r' (red_base q _ hy _ hu r'.ne)
        simp [code,testThird,valid',fromX a ha v uv,fromX b hb v uv,fromY c hc v uv,fromY d hd v uv]
  have pair (z) (hz : z ∈ R) (w) (hw : w ∈ R) (ne : z ≠ w) : redc (code z) (code w) = true := by
    rcases z with ⟨u,v⟩
    rcases w with ⟨t,r⟩
    have hu := (mem_filter.mp hz).1
    have ht := (mem_filter.mp hw).1
    have su : u ∈ Bl Q := mem_image_of_mem Prod.fst hu
    have st : t ∈ Bl Q := mem_image_of_mem Prod.fst ht
    have nz : f u ≠ 0 := bne_iff_ne.mp (List.all_eq_true.mp nonzero _ (hit _ hz))
    by_cases same : u = t
    · subst same
      have vr : v ≠ r := fun e => ne (by rw [e])
      have e := inside q u v (mem_bunch.mpr hu) r (mem_bunch.mpr ht) vr
      simpa [code,redc] using e
    · have red := red_base q u su t st same
      have kinds : f u ≠ f t := by
        intro eq
        have pos := good u t same red
        simp [allowed,←eq,nz] at pos
      rcases lt_or_gt_of_ne same with l|g
      · have e := between q l red v (mem_bunch.mpr hu) r (mem_bunch.mpr ht)
        simpa [code,redc,kinds] using e
      · have red' := red_base q t st u su (Ne.symm same)
        have e := between q g red' r (mem_bunch.mpr ht) v (mem_bunch.mpr hu)
        rw [← step_flip _ _ kinds] at e
        simpa [code,redc,kinds] using e
  have count : R.card ≤ 2 := by
    by_contra! three
    obtain ⟨p,hp,r,hr,t,ht,pr,pt,rt⟩ := two_lt_card.mp three
    exact loose_ok bound (hit p hp) (hit r hr) (hit t ht)
      (pair p hp r hr pr) (pair p hp t ht pt) (pair r hr t ht rt)
  let U := (B Q x).image (fun t => (x,t))
  let J := (B Q y).image (fun t => (y,t))
  have a' : U.card ≤ 2 := card_image_le.trans (red_pair q x)
  have b' : J.card ≤ 2 := card_image_le.trans (red_pair q y)
  have sub : Q ⊆ R ∪ (U ∪ J) := by
    rintro ⟨u,v⟩ h
    by_cases eq : u=x
    · subst u
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_bunch.mpr h)))
    by_cases dy : u=y
    · subst u
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_bunch.mpr h)))
    exact mem_union_left _ (mem_filter.mpr ⟨h,eq,dy⟩)
  have z := (card_le_card sub).trans (card_union_le R (U ∪ J))
  have w := card_union_le U J
  omega

theorem red_limit (q : Clique (expand H f) true Q) (s : safe f Q)
    (good : Suitable H f) : Q.card ≤ max 6 ((Bl Q).card + 1) := by
  by_cases small : Q.card ≤ 6
  · exact le_max_of_le_left small
  apply le_max_of_le_right
  rw [← count_bunch Q]
  change ∑ x ∈ Bl Q, (B Q x).card ≤ (Bl Q).card + 1
  by_cases ex : ∃ x ∈ Bl Q, 1 < (B Q x).card
  · obtain ⟨x,hx,x2⟩ := ex
    have le (y) (hy : y ∈ Bl Q) : (B Q y).card ≤ 1 + if y=x then 1 else 0 := by
      rcases lt_trichotomy y x with lt|eq|gt
      · have a : (B Q y).card ≤ 1 :=
          le_of_not_gt (fun y2 => small (red_small q s good hy hx lt y2 x2))
        simpa [lt.ne] using a
      · simpa [eq] using red_pair q x
      · have a : (B Q y).card ≤ 1 :=
          le_of_not_gt (fun y2 => small (red_small q s good hx hy gt x2 y2))
        simpa [gt.ne'] using a
    apply le_trans (sum_le_sum le)
    rw [sum_add_distrib,sum_ite_eq']
    simp [hx]
  · push Not at ex
    apply le_trans _ (Nat.le_add_right _ 1)
    simpa using sum_le_card_nsmul (Bl Q) (fun x => (B Q x).card) 1 ex

end RamseyRecords
