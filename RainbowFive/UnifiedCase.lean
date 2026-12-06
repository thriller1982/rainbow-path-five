import RainbowFive.SquareCase

namespace RainbowFive
namespace Graph

variable {V : Type} (G : Graph V)

theorem chord_of_three
    (hp : G.Proper) {v x y t : V} (hs : ¬ G.InRainbowSquare v)
    (evx : G.adj v x = true) (exy : G.adj x y = true)
    (evt : G.adj v t = true) (ety : G.adj t y = true)
    (a_b : G.color v x ≠ G.color x y)
    (b_a : G.color v t ≠ G.color v x) (b_b : G.color v t ≠ G.color x y) :
    G.color t y = G.color v x := by
  apply Classical.byContradiction
  intro z_a
  have v_x := G.ne_of_adj evx
  have x_y := G.ne_of_adj exy
  have v_t := G.ne_of_adj evt
  have t_y := G.ne_of_adj ety
  have etv := G.flip evt
  have eyt := G.flip ety
  have eyx := G.flip exy
  have t_x : t ≠ x := fun h => b_a (congrArg (G.color v) h)
  have v_y : v ≠ y := by
    intro h; subst y
    exact a_b (G.color_symm v x)
  have z_b : G.color t y ≠ G.color x y := by
    rw [G.color_symm t y, G.color_symm x y]
    exact G.color_ne hp eyt eyx t_x
  have z_vt : G.color t y ≠ G.color v t := by
    rw [G.color_symm v t]
    exact G.color_ne hp ety etv (Ne.symm v_y)
  exact hs ⟨x,y,t,by
    simp only [RainbowSquare,walk,pathColors,G.color_symm y t,G.color_symm t v]
    finish_path⟩

theorem fresh_neighbor_not_three {side : V → Bool} (hb : G.Bipartite side)
    {v x y z w : V} (hs : ¬ G.InRainbowSquare v)
    (path : G.RainbowPath [v,x,y,z]) (evw : G.adj v w = true)
    (f : G.color v w ∉ G.pathColors [v,x,y,z]) :
    w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  obtain ⟨nd,⟨evx,exy,eyz,_⟩,cn⟩ := path
  have hwv := Ne.symm (G.ne_of_adj evw)
  have hwx : w ≠ x := by intro h; subst w; exact f (by simp [pathColors])
  have hwy : w ≠ y := by intro h; subst w; exact hb evw (G.bip2 hb evx exy)
  refine ⟨hwv,hwx,hwy,?_⟩
  intro h; subst w
  apply hs
  have erz := G.flip evw
  simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at cn f
  obtain ⟨⟨ab,ac⟩,bc⟩ := cn
  obtain ⟨da,db,dc⟩ := f
  refine ⟨x,y,z,?_⟩
  simp only [RainbowSquare,walk,pathColors,G.color_symm z v]
  refine ⟨nd,?_⟩
  finish_path

theorem no_square_low_neighbor {side : V → Bool} (hb : G.Bipartite side)
    (hp : G.Proper) (hn : ¬ G.HasFive)
    (hd : ∀ t ∈ G.vertices, 3 ≤ G.deg t)
    {v x y z w : V} (hv : G.High v) (hs : ¬ G.InRainbowSquare v)
    (path : G.RainbowPath [v,x,y,z]) (evw : G.adj v w = true)
    (fresh : G.color v w ∉ G.pathColors [v,x,y,z]) :
    G.deg w ≤ 4 ∧ ∀ u, G.adj u w = true → 6 ≤ G.deg u → u = v := by
  have path0 := path
  obtain ⟨wv,wx,wy,wz⟩ := G.fresh_neighbor_not_three hb hs path evw fresh
  obtain ⟨nd,⟨evx,exy,eyz,_⟩,cn⟩ := path
  have ewv := G.flip evw
  have cwv := G.color_symm w v
  have swx := G.bip2 hb ewv evx
  have sxz := G.bip2 hb exy eyz
  have swz := swx.trans sxz
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at nd
  obtain ⟨⟨vx,vy,vz⟩,⟨xy,xz⟩,yz⟩ := nd
  simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at cn fresh
  obtain ⟨⟨ab,ac⟩,bc⟩ := cn
  obtain ⟨da,db,dc⟩ := fresh
  have hues {u : V} (ewu : G.adj w u = true) (uv : u ≠ v) :
      G.color w u = G.color v x ∨ G.color w u = G.color x y ∨
        G.color w u = G.color y z := by
    by_cases uy : u = y
    · subst u; exact Or.inl (G.chord_of_three hp hs evx exy evw ewu ab da db)
    have ux : u ≠ x := by intro h; subst u; exact hb ewu swx
    have uz : u ≠ z := by intro h; subst u; exact hb ewu swz
    have euw := G.flip ewu
    have uw := G.ne_of_adj euw
    have a4 := G.color_ne hp ewu ewv uv
    rw [cwv] at a4
    apply Classical.byContradiction
    intro cf
    simp only [not_or] at cf
    obtain ⟨ca,cb,cc⟩ := cf
    apply hn
    refine ⟨[u,w,v,x,y,z],rfl,?_⟩
    simp only [RainbowPath,walk,pathColors,G.color_symm u w,cwv]
    finish_path
  refine ⟨G.deg_le_of_colors hp w [G.color v w,G.color v x,G.color x y,G.color y z] ?_,?_⟩
  · intro u ewu
    by_cases uv : u = v
    · subst u; simp [cwv]
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact Or.inr (hues ewu uv)
  · intro u euw hhu
    apply Classical.byContradiction
    intro uv
    have ewu := G.flip euw
    have uw := G.ne_of_adj euw
    have uvSide := G.bip2 hb euw ewv
    have u_not_wcolor := G.color_ne hp ewu ewv uv
    rw [cwv] at u_not_wcolor
    have ux : u ≠ x := by intro h; subst u; exact hb ewu swx
    have aold : G.color w u = G.color v x ∨ G.color w u = G.color x y := by
      rcases hues ewu uv with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have uy : u ≠ y := by
          intro he; subst u
          exact ac ((G.chord_of_three hp hs evx exy evw ewu ab da db).symm.trans h)
        have ca : G.color w u ≠ G.color v x := by rw [h]; exact Ne.symm ac
        have cb : G.color w u ≠ G.color x y := by rw [h]; exact Ne.symm bc
        apply False.elim
        apply G.high_no_four hb hp hn hhu (x := w) (y := v) (z := x) (r := y)
        simp only [RainbowPath,walk,pathColors,G.color_symm u w,cwv]
        finish_path
    obtain ⟨t,evt,ft⟩ := G.exists_neighbor_fresh_color hp v (G.color v w :: G.pathColors [v,x,y,z])
      (show 4 < G.deg v from Nat.lt_of_lt_of_le (by decide : 4 < 6) hv)
    have ft0 : G.color v t ∉ G.pathColors [v,x,y,z] := fun hm => ft (List.mem_cons_of_mem _ hm)
    obtain ⟨tv,tx,ty,tz⟩ := G.fresh_neighbor_not_three hb hs path0 evt ft0
    simp only [pathColors,List.mem_cons,List.not_mem_nil,or_false,not_or] at ft
    obtain ⟨bd0,ba0,bb0,bc0⟩ := ft
    have tw : t ≠ w := fun h => bd0 (congrArg (G.color v) h)
    have ut : u ≠ t := by intro h; subst u; exact hb evt uvSide.symm
    have etv := G.flip evt
    have cevu := G.color_symm u w
    have ctv := G.color_symm t v
    have baU : G.color v t ≠ G.color w u := by
      rcases aold with ha | ha <;> rw [ha] <;> assumption
    have notTu (etu : G.adj t u = true) : False := by
      have eut := G.flip etu
      have ktA : G.color t u ≠ G.color w u := by
        rw [G.color_symm t u, G.color_symm w u]
        exact G.color_ne hp eut euw tw
      have ktB : G.color t u ≠ G.color v t := by
        rw [← ctv]
        exact G.color_ne hp etu etv uv
      have ktD : G.color t u = G.color v w := by
        apply Classical.byContradiction
        intro k
        apply hs
        refine ⟨w,u,t,?_⟩
        simp only [RainbowSquare,walk,pathColors,G.color_symm u t,ctv]
        finish_path
      by_cases uy : u = y
      · subst u
        exact da (ktD.symm.trans (G.chord_of_three hp hs evx exy evt etu ab ba0 bb0))
      · apply G.high_no_four hb hp hn hhu (x := t) (y := v) (z := x) (r := y)
        simp only [RainbowPath,walk,pathColors,G.color_symm u t,ktD,ctv]
        finish_path
    have t_bound : G.deg t ≤ 2 := by
      apply G.deg_le_of_colors hp t [G.color v t, G.color w u]
      intro s ets
      by_cases sv : s = v
      · subst s; simp [ctv]
      · have su : s ≠ u := fun h => notTu (h ▸ ets)
        have st := Ne.symm (G.ne_of_adj ets)
        have stw := G.bip2 hb etv evw
        have stx := G.bip2 hb etv evx
        have stz := stx.trans sxz
        have sw : s ≠ w := by intro h; subst s; exact hb ets stw
        have sx : s ≠ x := by intro h; subst s; exact hb ets stx
        have sz : s ≠ z := by intro h; subst s; exact hb ets stz
        have ksB : G.color t s ≠ G.color v t := by
          rw [← ctv]
          exact G.color_ne hp ets etv sv
        have either : G.color t s = G.color w u ∨ G.color t s = G.color v w := by
          apply Classical.byContradiction
          intro no
          simp only [not_or] at no
          obtain ⟨ksU,ksD⟩ := no
          apply G.high_no_four hb hp hn hhu (x := w) (y := v) (z := t) (r := s)
          simp only [RainbowPath,walk,pathColors,cevu,cwv]
          finish_path
        have notD : G.color t s ≠ G.color v w := by
          by_cases sy : s = y
          · subst s
            rw [G.chord_of_three hp hs evx exy evt ets ab ba0 bb0]
            exact Ne.symm da
          · intro he
            apply hn
            refine ⟨[s,t,v,x,y,z],rfl,?_⟩
            have est := G.flip ets
            simp only [RainbowPath,walk,pathColors,G.color_symm s t,he,ctv]
            finish_path
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr (either.resolve_right notD)
    have t_min := hd t (G.ends evt).2
    omega

end Graph
end RainbowFive
