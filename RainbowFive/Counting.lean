import RainbowFive.Basic

namespace RainbowFive

private theorem counting_sum_append {A : Type} (f : A → Nat) (L R : List A) :
    ((L++R).map f).sum = (L.map f).sum + (R.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem counting_sum_add {A : Type} (L : List A) (f g : A → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

private theorem counting_sum_bound {A : Type} (L : List A) (f : A → Nat) (C : Nat)
    (h : ∀ x ∈ L, f x ≤ C) : (L.map f).sum ≤ C * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem counting_perm_sum {A : Type} {L R : List A} (f : A → Nat)
    (h : L.Perm R) : (L.map f).sum = (R.map f).sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem counting_sum_erase {A : Type} [DecidableEq A] (L : List A)
    (hnd : L.Nodup) {a : A} (ha : a ∈ L) (f : A → Nat) :
    ((L.filter (fun x => x != a)).map f).sum + f a = (L.map f).sum := by
  rw [← hnd.erase_eq_filter]
  have h := counting_perm_sum f (List.perm_cons_erase ha)
  simp only [List.map_cons,List.sum_cons] at h
  omega

private theorem counting_indicator {A : Type} (L : List A) (p : A → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [List.filter_cons,h,ih] <;> omega

private theorem counting_nodup_append {A : Type} {L R : List A}
    (hL : L.Nodup) (hR : R.Nodup) (hd : ∀ x ∈ L, x ∉ R) :
    (L++R).Nodup := by
  induction L with
  | nil => simpa
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,ih hL.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hL.1 ha
    · exact hd a (List.mem_cons_self _ _) ha

private theorem counting_perm_from_nodup {A : Type} [DecidableEq A] {L R : List A}
    (hL : L.Nodup) (hR : R.Nodup) (hm : ∀ x, x ∈ L ↔ x ∈ R) :
    L.Perm R := by
  induction L generalizing R with
  | nil =>
    have hr : R = [] := by
      cases R with
      | nil => rfl
      | cons a t =>
        have bad := (hm a).mpr (List.mem_cons_self _ _)
        simp at bad
    simp [hr]
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have ha := (hm a).mp (List.mem_cons_self _ _)
    have htail : t.Perm (R.erase a) := by
      apply ih hL.2 (hR.sublist (List.erase_sublist _ _))
      intro x
      by_cases hxa : x = a
      · subst x
        rw [hR.erase_eq_filter]
        simp [hL.1]
      · rw [List.mem_erase_of_ne hxa, ← hm x, List.mem_cons]
        simp [hxa]
    exact (List.Perm.cons a htail).trans (List.perm_cons_erase ha).symm

section GraphCounting

variable {V : Type} [DecidableEq V]

/-- Exactly one vertex is removed by deleting a listed vertex. -/
theorem erase_card_succ (G : Graph V) {v : V} (hv : v ∈ G.vertices) :
    (G.erase v).vertices.length + 1 = G.vertices.length := by
  change (G.vertices.filter (fun x => x != v)).length + 1 = G.vertices.length
  rw [← G.nodup_vertices.erase_eq_filter, List.length_erase_of_mem hv]
  have := List.length_pos_of_mem hv
  omega

private theorem neighbors_erase_of_ne (G : Graph V) {u v : V} (h : u ≠ v) :
    (G.erase v).neighbors u = (G.neighbors u).filter (fun x => x != v) := by
  have hh : (u != v) = true := by simpa using h
  simp [Graph.erase,Graph.neighbors,hh,List.filter_filter,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private theorem degree_erase_add_indicator (G : Graph V) {u v : V} (h : u ≠ v) :
    (G.erase v).deg u + (if G.adj u v then 1 else 0) = G.deg u := by
  have hn := neighbors_erase_of_ne G h
  have hnd : (G.neighbors u).Nodup := G.nodup_vertices.filter _
  unfold Graph.deg
  rw [hn]
  cases hadj : G.adj u v with
  | false =>
    rw [List.filter_eq_self.mpr ?_]
    · simp [hadj]
    · intro x hx
      by_cases hxv : x = v
      · subst x
        have hbad := (List.mem_filter.mp hx).2
        simp [hadj] at hbad
      · simp [hxv]
  | true =>
    have hv : v ∈ G.neighbors u := List.mem_filter.mpr ⟨(G.ends hadj).2, hadj⟩
    rw [← hnd.erase_eq_filter,List.length_erase_of_mem hv]
    simp only [hadj, if_true]
    have := List.length_pos_of_mem hv
    omega

/-- Deleting a vertex removes its degree from each side of the degree sum. -/
theorem degreeSum_erase_add (G : Graph V) {v : V} (hv : v ∈ G.vertices) :
    (G.erase v).degreeSum + 2 * G.deg v = G.degreeSum := by
  let R := G.vertices.filter (fun x => x != v)
  let f := (G.erase v).deg
  let g := fun x => if G.adj x v then 1 else 0
  have hR : (G.erase v).vertices = R := rfl
  have hcount : (R.map g).sum = G.deg v := by
    unfold g
    rw [counting_indicator]
    unfold R Graph.deg Graph.neighbors
    rw [List.filter_filter]
    apply congrArg List.length
    congr 1
    funext x
    rw [G.symm x v]
    by_cases h : x = v
    · subst x; simp [G.loopless]
    · simp [h]
  have hEq : (R.map (fun x => f x + g x)).sum = (R.map G.deg).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    apply degree_erase_add_indicator
    simpa using (List.mem_filter.mp hx).2
  rw [counting_sum_add, hcount] at hEq
  have hwhole := counting_sum_erase G.vertices G.nodup_vertices hv G.deg
  change (R.map G.deg).sum + G.deg v = G.degreeSum at hwhole
  have herase : (G.erase v).degreeSum = (R.map f).sum := by
    simp [Graph.degreeSum,hR,f]
  omega

/-- Preserve any deletion-closed graph predicate while peeling degree-at-most-two vertices. -/
theorem exists_min_degree_three {P : Graph V → Prop}
    (hp : ∀ G v, P G → P (G.erase v)) (G : Graph V) (hP : P G)
    (hne : G.vertices ≠ []) (hd : 5 * G.vertices.length ≤ G.degreeSum) :
    ∃ K : Graph V, P K ∧ K.vertices ≠ [] ∧ 5*K.vertices.length ≤ K.degreeSum ∧
      ∀ v ∈ K.vertices, 3 ≤ K.deg v := by
  have aux : ∀ n (J : Graph V), J.vertices.length = n → P J →
      J.vertices ≠ [] → 5*J.vertices.length ≤ J.degreeSum →
      ∃ K : Graph V, P K ∧ K.vertices ≠ [] ∧ 5*K.vertices.length ≤ K.degreeSum ∧
        ∀ v ∈ K.vertices, 3 ≤ K.deg v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro J hlen hPJ hneJ hdJ
      by_cases h : ∀ v ∈ J.vertices, 3 ≤ J.deg v
      · exact ⟨J,hPJ,hneJ,hdJ,h⟩
      · obtain ⟨v,hv,hvdeg⟩ : ∃ v, v ∈ J.vertices ∧ J.deg v < 3 := by
          apply Classical.byContradiction
          intro hbad
          exact h (fun u hu => by
            by_cases hld : J.deg u < 3
            · exact False.elim (hbad ⟨u,hu,hld⟩)
            · omega)
        have hV := erase_card_succ J hv
        have hD := degreeSum_erase_add J hv
        have hne' : (J.erase v).vertices ≠ [] := by
          intro hz
          have hd0 : (J.erase v).degreeSum = 0 := by unfold Graph.degreeSum; rw [hz]; rfl
          simp [hz] at hV
          omega
        have hd' : 5*(J.erase v).vertices.length ≤ (J.erase v).degreeSum := by omega
        exact ih (J.erase v).vertices.length (by omega) (J.erase v) rfl (hp J v hPJ) hne' hd'
  exact aux _ G rfl hP hne hd

/-- Degree deficit of at least one per high vertex when every high vertex
    owns sufficiently many distinct low neighbors, none with a second high neighbor. -/
theorem degree_deficit_groups (G : Graph V) (L : V → List V)
    (hL : ∀ v ∈ G.vertices, 6 ≤ G.deg v →
      (L v).Nodup ∧ G.deg v ≤ (L v).length + 4 ∧
        ∀ w ∈ L v, G.adj v w = true ∧ G.deg w ≤ 4 ∧
          ∀ u, G.adj u w = true → 6 ≤ G.deg u → u = v) :
    G.degreeSum + (G.vertices.filter (fun v => decide (6 ≤ G.deg v))).length ≤
      5*G.vertices.length := by
  let H := G.vertices.filter (fun v => decide (6 ≤ G.deg v))
  let B := fun v => v :: L v
  let A := H.flatMap B
  let R := G.vertices.filter (fun x => !(A.contains x))
  have hH (v : V) : v ∈ H ↔ v ∈ G.vertices ∧ 6 ≤ G.deg v := by
    simp [H,List.mem_filter]
  have single_nd (v : V) (hv : v ∈ H) : (B v).Nodup := by
    have hh := (hH v).mp hv
    have hLv := hL v hh.1 hh.2
    refine List.nodup_cons.mpr ⟨?_,hLv.1⟩
    intro hx
    have hvlo := (hLv.2.2 v hx).2.1
    omega
  have group_mem (v : V) (hv : v ∈ H) (x : V) (hx : x ∈ B v) : x ∈ G.vertices := by
    have hh := (hH v).mp hv
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hh.1
    · exact (G.ends ((hL v hh.1 hh.2).2.2 x hx).1).2
  have pair_disj (v w : V) (hv : v ∈ H) (hw : w ∈ H) (hne : v ≠ w)
      (x : V) (hx : x ∈ B v) : x ∉ B w := by
    intro hy
    have hhv := (hH v).mp hv
    have hhw := (hH w).mp hw
    have hgroupv := (hL v hhv.1 hhv.2).2.2
    have hgroupw := (hL w hhw.1 hhw.2).2.2
    rcases List.mem_cons.mp hx with h | hx <;>
      rcases List.mem_cons.mp hy with h' | hy
    · exact hne (h.symm.trans h')
    · subst x
      have hlow := (hgroupw v hy).2.1
      omega
    · subst x
      have hlow := (hgroupv w hx).2.1
      omega
    · exact hne ((hgroupw x hy).2.2 v (hgroupv x hx).1 hhv.2)
  have grouped_nd : A.Nodup := by
    have hh : ∀ T : List V, T.Nodup → (∀ v ∈ T, v ∈ H) → (T.flatMap B).Nodup := by
      intro T
      induction T with
      | nil => simp
      | cons v t ih =>
        intro hnd hsub
        have hpair := List.nodup_cons.mp hnd
        have hv : v ∈ H := hsub v (List.mem_cons_self _ _)
        have ht (w : V) (hw : w ∈ t) : w ∈ H := hsub w (List.mem_cons_of_mem _ hw)
        rw [List.flatMap_cons]
        apply counting_nodup_append (single_nd v hv) (ih hpair.2 ht)
        intro x hx hxt
        obtain ⟨w,hw,hxw⟩ := List.mem_flatMap.mp hxt
        have hne : v ≠ w := fun hh => hpair.1 (hh ▸ hw)
        exact pair_disj v w hv (ht w hw) hne x hx hxw
    exact hh H (G.nodup_vertices.filter _) (fun _ hx => hx)
  have hmemR (x : V) : x ∈ R ↔ x ∈ G.vertices ∧ x ∉ A := by simp [R,List.mem_filter]
  have hmemA (x : V) (hx : x ∈ A) : x ∈ G.vertices := by
    obtain ⟨v,hv,hxv⟩ := List.mem_flatMap.mp hx
    exact group_mem v hv x hxv
  have append_nd : (A++R).Nodup := by
    apply counting_nodup_append grouped_nd (G.nodup_vertices.filter _)
    intro x hx hxR
    exact ((hmemR x).mp hxR).2 hx
  have hperm : (A++R).Perm G.vertices := by
    apply counting_perm_from_nodup append_nd G.nodup_vertices
    intro x
    constructor
    · intro hx
      rcases List.mem_append.mp hx with ha | hr
      · exact hmemA x ha
      · exact ((hmemR x).mp hr).1
    · intro hx
      by_cases ha : x ∈ A
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ ((hmemR x).mpr ⟨hx,ha⟩)
  have group_bounds (T : List V) (hsub : ∀ v ∈ T, v ∈ H) :
      ((T.flatMap B).map G.deg).sum + T.length ≤ 5*(T.flatMap B).length := by
    induction T with
    | nil => simp
    | cons v t ih =>
      have hh := (hH v).mp (hsub v (List.mem_cons_self _ _))
      have hgroup := hL v hh.1 hh.2
      have hsum := counting_sum_bound (L v) G.deg 4 (fun w hw => (hgroup.2.2 w hw).2.1)
      have ht := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hvdeg := hgroup.2.1
      have hb : ((B v).map G.deg).sum ≤ G.deg v+4*(L v).length := by
        exact Nat.add_le_add_left hsum (G.deg v)
      have hlenB : (B v).length = (L v).length+1 := rfl
      rw [List.flatMap_cons,counting_sum_append,List.length_append,List.length_cons,hlenB]
      omega
  have hgroup := group_bounds H (fun x hx => hx)
  have hrest := counting_sum_bound R G.deg 5 (fun x hx => by
    have hh := (hmemR x).mp hx
    by_cases hhigh : 6 ≤ G.deg x
    · have hHx : x ∈ H := (hH x).mpr ⟨hh.1,hhigh⟩
      exact False.elim (hh.2 (List.mem_flatMap.mpr ⟨x,hHx,List.mem_cons_self _ _⟩))
    · omega)
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  have hSum := counting_perm_sum G.deg hperm
  rw [counting_sum_append] at hSum
  change ((A.map G.deg).sum + (R.map G.deg).sum) = G.degreeSum at hSum
  change G.degreeSum+H.length ≤ 5*G.vertices.length
  change (A.map G.deg).sum+H.length ≤ 5*A.length at hgroup
  omega

theorem degree_five_of_average_and_upper (G : Graph V)
    (havg : 5*G.vertices.length ≤ G.degreeSum)
    (hub : ∀ v ∈ G.vertices, G.deg v ≤ 5) :
    ∀ v ∈ G.vertices, G.deg v = 5 := by
  intro v hv
  let R := G.vertices.filter (fun x => x != v)
  have hRle := counting_sum_bound R G.deg 5 (fun x hx => hub x (List.mem_filter.mp hx).1)
  have hSum := counting_sum_erase G.vertices G.nodup_vertices hv G.deg
  change (R.map G.deg).sum + G.deg v = G.degreeSum at hSum
  have hLen := erase_card_succ G hv
  change R.length + 1 = G.vertices.length at hLen
  have hvb := hub v hv
  omega


/-- The disjoint deficit condition at average degree at least five forces regularity. -/
theorem degree_five_of_groups_and_average (G : Graph V)
    (havg : 5*G.vertices.length ≤ G.degreeSum) (L : V → List V)
    (hL : ∀ v ∈ G.vertices, 6 ≤ G.deg v →
      (L v).Nodup ∧ G.deg v ≤ (L v).length + 4 ∧
        ∀ w ∈ L v, G.adj v w = true ∧ G.deg w ≤ 4 ∧
          ∀ u, G.adj u w = true → 6 ≤ G.deg u → u = v) :
    ∀ v ∈ G.vertices, G.deg v = 5 := by
  apply degree_five_of_average_and_upper G havg
  intro v hv
  have hDef := degree_deficit_groups G L hL
  by_cases hh : 6 ≤ G.deg v
  · have hm : v ∈ G.vertices.filter (fun x => decide (6 ≤ G.deg x)) :=
      List.mem_filter.mpr ⟨hv,decide_eq_true hh⟩
    have hc := List.length_pos_of_mem hm
    omega
  · omega

end GraphCounting
end RainbowFive
