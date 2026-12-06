import RainbowFive.Basic

namespace RainbowFive

theorem length_le_of_nodup_contained {V : Type} [DecidableEq V]
    {l r : List V} (hn : l.Nodup) (hs : ∀ {x}, x ∈ l → x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    have ha := hs (List.mem_cons_self a t)
    have hlen := List.length_erase_of_mem ha
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
    have hsub : ∀ {x}, x ∈ t → x ∈ r.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => hne (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hx))
    have hh := ih ht hsub
    simp only [List.length_cons]
    rw [hlen] at hh
    exact Nat.add_le_of_le_sub (List.length_pos_of_mem ha) hh

namespace Graph
variable {V : Type} (G : Graph V)

theorem deg_le_of_colors (hp : G.Proper) (v : V) (palette : List Nat)
    (hc : ∀ {w}, G.adj v w = true → G.color v w ∈ palette) : G.deg v ≤ palette.length := by
  have hn : ((G.neighbors v).map (G.color v)).Nodup := by
    change ((G.neighbors v).map (G.color v)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply (G.nodup_neighbors v).imp_of_mem
    intro x y hx hy hne
    exact G.color_ne hp (G.mem_neighbors.mp hx) (G.mem_neighbors.mp hy) hne
  have hh := length_le_of_nodup_contained hn (r := palette) (by
    intro c hc'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc'
    exact hc (G.mem_neighbors.mp hw))
  simpa [deg] using hh

theorem exists_neighbor_fresh_color (hp : G.Proper) (v : V) (palette : List Nat)
    (h : palette.length < G.deg v) : ∃ w, G.adj v w = true ∧ G.color v w ∉ palette := by
  classical
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le_of_lt h (G.deg_le_of_colors hp v palette (by
    intro w hw
    apply Classical.byContradiction
    intro hc
    exact hn ⟨w, hw, hc⟩))

theorem exists_three {side : V → Bool} (hb : G.Bipartite side) (hp : G.Proper)
    (hd : ∀ v ∈ G.vertices, 3 ≤ G.deg v) {v : V} (hv : v ∈ G.vertices) :
    ∃ x y z, G.RainbowPath [v,x,y,z] := by
  obtain ⟨x, evx, _⟩ := G.exists_neighbor_fresh_color hp v [] (by
    simpa using Nat.lt_of_lt_of_le (by decide : 0 < 3) (hd v hv))
  obtain ⟨y, exy, cy⟩ := G.exists_neighbor_fresh_color hp x [G.color v x] (by
    simpa using Nat.lt_of_lt_of_le (by decide : 1 < 3) (hd x (G.ends evx).2))
  obtain ⟨z, eyz, cz⟩ := G.exists_neighbor_fresh_color hp y [G.color v x, G.color x y] (by
    simpa using hd y (G.ends exy).2)
  have hvx := G.ne_of_adj evx
  have hxy := G.ne_of_adj exy
  have hyz := G.ne_of_adj eyz
  have hvy : v ≠ y := by
    intro e
    subst y
    exact cy (by simp [G.color_symm x v])
  have hxz : x ≠ z := by
    intro e
    subst z
    exact cz (by simp [G.color_symm y x])
  have hvz : v ≠ z := by
    intro e
    subst z
    exact hb eyz (G.bip2 hb evx exy).symm
  exact ⟨x, y, z, by
    refine ⟨?_, ⟨evx, exy, eyz, trivial⟩, ?_⟩
    · simp [List.nodup_cons, hvx, hvy, hvz, hxy, hxz, hyz]
    · simp only [pathColors, List.mem_cons, List.not_mem_nil, or_false, not_or] at cy cz
      simp only [pathColors, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨Ne.symm cy, Ne.symm cz.1⟩, Ne.symm cz.2⟩⟩

theorem fresh_from_four {side : V → Bool} (hb : G.Bipartite side)
    (hn : ¬ G.HasFive) {v x y z r w : V} (path : G.RainbowPath [v,x,y,z,r])
    (e : G.adj v w = true) (hc : G.color v w ∉ G.pathColors [v,x,y,z,r]) :
    w = z ∧ G.RainbowSquare v x y z := by
  obtain ⟨nd, wlk, cols⟩ := path
  rcases wlk with ⟨evx, exy, eyz, ezr, _⟩
  have hin : w ∈ [v,x,y,z,r] := by
    apply Classical.byContradiction
    intro hi
    apply hn
    refine ⟨[w,v,x,y,z,r], rfl, List.nodup_cons.mpr ⟨hi, nd⟩,
      ⟨G.flip e, evx, exy, eyz, ezr, trivial⟩, ?_⟩
    change (G.color w v :: G.pathColors [v,x,y,z,r]).Nodup
    exact List.nodup_cons.mpr ⟨by rwa [G.color_symm w v], cols⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  have hwz : w = z := by
    rcases hin with h|h|h|h|h
    · exact ((G.ne_of_adj e) h.symm).elim
    · subst w
      exact (hc (by simp [pathColors])).elim
    · subst w
      exact (hb e (G.bip2 hb evx exy)).elim
    · exact h
    · subst w
      exact (hb e ((G.bip2 hb evx exy).trans (G.bip2 hb eyz ezr))).elim
  subst w
  refine ⟨rfl, ?_, ⟨evx, exy, eyz, G.flip e, trivial⟩, ?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,not_false_eq_true,and_true] at nd ⊢
    exact ⟨⟨nd.1.1,nd.1.2.1,nd.1.2.2.1⟩,
      ⟨nd.2.1.1,nd.2.1.2.1⟩,nd.2.2.1.1⟩
  · rw [show G.pathColors [v,x,y,z,v] = [G.color v x,G.color x y,G.color y z,G.color v z]
        by simp [pathColors, G.color_symm z v]]
    simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,not_false_eq_true,and_true] at cols hc ⊢
    exact ⟨⟨cols.1.1, cols.1.2.1, Ne.symm hc.1⟩,
      ⟨cols.2.1.1,Ne.symm hc.2.1⟩,Ne.symm hc.2.2.1⟩

theorem high_no_four {side : V → Bool} (hb : G.Bipartite side) (hp : G.Proper)
    (hn : ¬ G.HasFive) {v x y z r : V} (hh : G.High v) :
    ¬ G.RainbowPath [v,x,y,z,r] := by
  intro path
  obtain ⟨w, ew, cw⟩ := G.exists_neighbor_fresh_color hp v
    (G.color v z :: G.pathColors [v,x,y,z,r]) (by
      change 5 < G.deg v
      exact hh)
  simp only [List.mem_cons, not_or] at cw
  exact cw.1 (congrArg (G.color v) (G.fresh_from_four hb hn path ew cw.2).1)

theorem square_neighbor {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free)
    (hp : G.Proper) (hn : ¬ G.HasFive) {v x y z w : V} (sq : G.RainbowSquare v x y z)
    (evw : G.adj v w = true) (fresh : G.color v w ∉ G.pathColors [v,x,y,z,v]) :
    w ∉ [v,x,y,z] ∧ (∀ {u}, G.adj w u = true → u ≠ v →
        u ∉ [v,x,y,z] ∧ (G.color w u = G.color x y ∨ G.color w u = G.color y z)) ∧ G.deg w ≤ 3 := by
  obtain ⟨nd, ⟨evx, exy, eyz, ezv, _⟩, cn⟩ := sq
  have evz := G.flip ezv
  have svy := G.bip2 hb evx exy
  have swx := G.bip2 hb (G.flip evw) evx
  have swz := G.bip2 hb (G.flip evw) evz
  rw [show G.pathColors [v,x,y,z,v] = [G.color v x,G.color x y,G.color y z,G.color v z]
        by simp [pathColors, G.color_symm z v]] at cn fresh
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
  have hw : w ∉ [v,x,y,z] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨Ne.symm (G.ne_of_adj evw), ?_, ?_, ?_⟩
    · intro he; exact fresh.1 (congrArg (G.color v) he)
    · intro he; exact hb evw (svy.trans (congrArg side he).symm)
    · intro he; exact fresh.2.2.2 (congrArg (G.color v) he)
  have every {u : V} (ewu : G.adj w u = true) (huv : u ≠ v) :
      u ∉ [v,x,y,z] ∧ (G.color w u = G.color x y ∨ G.color w u = G.color y z) := by
    have hu : u ∉ [v,x,y,z] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw ⊢
      refine ⟨huv, ?_, ?_, ?_⟩
      · intro he; exact hb ewu (swx.trans (congrArg side he).symm)
      · intro he
        subst u
        have hxy : x ≠ z := by
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
            List.nodup_nil,not_false_eq_true,and_true] at nd
          exact nd.2.1.2
        exact hk huv.symm hxy (Ne.symm hw.2.1) (Ne.symm hw.2.2.2)
          evx evz evw (G.flip exy) eyz (G.flip ewu)
      · intro he; exact hb ewu (swz.trans (congrArg side he).symm)
    refine ⟨hu, ?_⟩
    apply Classical.byContradiction
    intro notbc
    simp only [not_or] at notbc
    have nev : G.color w u ≠ G.color v w := by
      rw [G.color_symm v w]
      exact G.color_ne hp ewu (G.flip evw) huv
    have hwu : u ≠ w := Ne.symm (G.ne_of_adj ewu)
    have hpa : [v,x,y,z].Nodup := nd
    have hpr : [v,z,y,x].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,not_false_eq_true,and_true] at nd ⊢
      exact ⟨⟨nd.1.2.2,nd.1.2.1,nd.1.1⟩,
        ⟨Ne.symm nd.2.2,Ne.symm nd.2.1.2⟩,Ne.symm nd.2.1.1⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,not_false_eq_true,and_true] at cn
    by_cases fa : G.color w u = G.color v x
    · apply hn
      refine ⟨[u,w,v,z,y,x],rfl,?_,⟨G.flip ewu,G.flip evw,evz,G.flip eyz,G.flip exy,trivial⟩,?_⟩
      · apply List.nodup_cons.mpr
        exact ⟨by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu ⊢
          exact ⟨hwu,hu.1,hu.2.2.2,hu.2.2.1,hu.2.1⟩, List.nodup_cons.mpr
          ⟨by simpa [List.mem_cons, or_left_comm, or_comm, or_assoc] using hw,hpr⟩⟩
      · simp only [pathColors,G.color_symm u w,G.color_symm w v,G.color_symm z y,G.color_symm y x,
          List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
          List.nodup_nil,not_false_eq_true,and_true]
        exact ⟨⟨nev,fa ▸ cn.1.2.2,notbc.2,notbc.1⟩,
          ⟨fresh.2.2.2,fresh.2.2.1,fresh.2.1⟩,
          ⟨Ne.symm cn.2.2,Ne.symm cn.2.1.2⟩,Ne.symm cn.2.1.1⟩
    · apply hn
      refine ⟨[u,w,v,x,y,z],rfl,?_,⟨G.flip ewu,G.flip evw,evx,exy,eyz,trivial⟩,?_⟩
      · exact List.nodup_cons.mpr ⟨by simpa [List.mem_cons, not_or] using
          (show u ≠ w ∧ u ∉ [v,x,y,z] from ⟨hwu,hu⟩),List.nodup_cons.mpr ⟨hw,hpa⟩⟩
      · simp only [pathColors,G.color_symm u w,G.color_symm w v,List.nodup_cons,
          List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,not_false_eq_true,and_true]
        exact ⟨⟨nev,fa,notbc.1,notbc.2⟩,⟨fresh.1,fresh.2.1,fresh.2.2.1⟩,
          ⟨cn.1.1,cn.1.2.1⟩,cn.2.1.1⟩
  refine ⟨hw, @every, G.deg_le_of_colors hp w [G.color v w,G.color x y,G.color y z] ?_⟩
  intro u ewu
  by_cases hu : u = v
  · subst u; simp [G.color_symm w v]
  · have hh := (every ewu hu).2
    simpa [List.mem_cons] using (Or.inr hh : G.color w u = G.color v w ∨
      (G.color w u = G.color x y ∨ G.color w u = G.color y z))

theorem min_five_has_five {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free)
    (hp : G.Proper) (hV : G.vertices ≠ [])
    (hd : ∀ v ∈ G.vertices, 5 ≤ G.deg v) : G.HasFive := by
  apply Classical.byContradiction
  intro hn
  have nosq {v x y z : V} (hs : G.RainbowSquare v x y z) : False := by
    have hv := (G.ends (show G.adj v x = true from hs.2.1.1)).1
    obtain ⟨w, hw, hc⟩ := G.exists_neighbor_fresh_color hp v (G.pathColors [v,x,y,z,v])
      (show 4 < G.deg v from hd v hv)
    have h1 := (G.square_neighbor hb hk hp hn hs hw hc).2.2
    have h2 := hd w (G.ends hw).2
    exact (by omega : False)
  obtain ⟨v,hv⟩ : ∃ v, v ∈ G.vertices := by
    cases h : G.vertices with
    | nil => exact (hV h).elim
    | cons a t => exact ⟨a, by simp [h]⟩
  have h3 (a : V) (ha : a ∈ G.vertices) : 3 ≤ G.deg a := Nat.le_trans (by decide) (hd a ha)
  obtain ⟨x,y,z,nd,wlk,co⟩ := G.exists_three hb hp h3 hv
  obtain ⟨evx,exy,eyz,_⟩ := wlk
  obtain ⟨r,ezr,cr⟩ := G.exists_neighbor_fresh_color hp z
    (G.color z v :: G.pathColors [v,x,y,z]) (show 4 < G.deg z from hd z (G.ends eyz).2)
  have hrV : r ≠ v := by
    intro hr
    subst r
    exact cr (List.mem_cons_self ..)
  have hrX : r ≠ x := by
    intro hr
    subst r
    exact hb ezr (G.bip2 hb exy eyz).symm
  have hrY : r ≠ y := by
    intro hr
    subst r
    apply cr
    simp [pathColors, G.color_symm z y]
  have hrZ := Ne.symm (G.ne_of_adj ezr)
  have fp : G.RainbowPath [v,x,y,z,r] := by
    refine ⟨?_,⟨evx,exy,eyz,ezr,trivial⟩,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,not_false_eq_true,and_true] at nd ⊢
      exact ⟨⟨nd.1.1,nd.1.2.1,nd.1.2.2,Ne.symm hrV⟩,
        ⟨nd.2.1.1,nd.2.1.2,Ne.symm hrX⟩,⟨nd.2.2,Ne.symm hrY⟩,Ne.symm hrZ⟩
    · simp only [pathColors,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,not_false_eq_true,and_true] at co cr ⊢
      exact ⟨⟨co.1.1,co.1.2,Ne.symm cr.2.1⟩,⟨co.2,Ne.symm cr.2.2.1⟩,Ne.symm cr.2.2.2⟩
  obtain ⟨w,ew,cw⟩ := G.exists_neighbor_fresh_color hp v (G.pathColors [v,x,y,z,r])
    (show 4 < G.deg v from hd v hv)
  exact nosq (G.fresh_from_four hb hn fp ew cw).2

end Graph
end RainbowFive
