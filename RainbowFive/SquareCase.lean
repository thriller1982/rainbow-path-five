import RainbowFive.Paths

namespace RainbowFive
namespace Graph

variable {V : Type} (G : Graph V)

macro "finish_path" : tactic =>
  `(tactic| (simp only [RainbowPath, RainbowSquare, walk, pathColors, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] <;>
    (repeat first | assumption | exact Ne.symm (by assumption) | exact True.intro | constructor)))

private theorem square_second_le_four_first {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hp : G.Proper)
    (hn : ¬ G.HasFive) {v x y z w u : V} (hv : G.High v)
    (sq : G.RainbowSquare v x y z) (evw : G.adj v w = true)
    (fresh : G.color v w ∉ G.pathColors [v,x,y,z,v])
    (ewu : G.adj w u = true) (huv : u ≠ v) (cu : G.color w u = G.color x y) :
    G.deg u ≤ 4 := by
  obtain ⟨hw, hall, _⟩ := G.square_neighbor hb hk hp hn sq evw fresh
  obtain ⟨hu, _⟩ := hall ewu huv
  obtain ⟨nd, ⟨evx, exy, eyz, ezv, _⟩, cn⟩ := sq
  have evz := G.flip ezv
  have ezy := G.flip eyz
  have evu := G.flip ewu
  have ewv := G.flip evw
  have cwv := G.color_symm w v
  have cuw := (G.color_symm u w).trans cu
  have cvz := G.color_symm z v
  have czy := G.color_symm z y
  have huvS := G.bip2 hb evw ewu
  have hvyS := G.bip2 hb evx exy
  have wv := G.ne_of_adj ewv
  have uw := G.ne_of_adj evu
  simp only [pathColors,cvz,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at cn fresh
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at nd hw hu
  obtain ⟨⟨vx,vy,vz⟩,⟨xy,xz⟩,yz⟩ := nd
  obtain ⟨_,wx,wy,wz⟩ := hw
  obtain ⟨_,ux,uy,uz⟩ := hu
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := cn
  obtain ⟨ea,eb,ec,ed⟩ := fresh
  have no_uz (huz : G.adj u z = true) : False := by
    have ezu := G.flip huz
    have eaw := G.color_symm z u
    have kb : G.color u z ≠ G.color x y := by
      intro he
      exact wz (hp evu huz (cuw.trans he.symm))
    have kc : G.color u z ≠ G.color y z := by
      rw [G.color_symm u z, G.color_symm y z]
      exact G.color_ne hp ezu ezy uy
    have ka : G.color u z = G.color v x := by
      apply Classical.byContradiction
      intro ka
      apply G.high_no_four hb hp hn hv (x := x) (y := y) (z := z) (r := u)
      simp only [RainbowPath,walk,pathColors,eaw]
      finish_path
    have ke : G.color u z ≠ G.color v w := fun he => ea (he.symm.trans ka)
    apply G.high_no_four hb hp hn hv (x := w) (y := u) (z := z) (r := y)
    simp only [RainbowPath,walk,pathColors,cu,czy]
    finish_path
  apply G.deg_le_of_colors hp u [G.color x y,G.color y z,G.color v z,G.color v w]
  intro s eus
  by_cases hsw : s = w
  · subst s; simp [cuw]
  by_cases hsz : s = z
  · subst s; exact (no_uz eus).elim
  have hsv : s ≠ v := by
    intro he; subst s
    exact hb eus huvS.symm
  have hsy : s ≠ y := by
    intro he; subst s
    exact hb eus (huvS.symm.trans hvyS)
  have hsu := Ne.symm (G.ne_of_adj eus)
  have esu := G.flip eus
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  apply Classical.byContradiction
  intro cs
  simp only [not_or] at cs
  obtain ⟨cb,cc,cd2,ce⟩ := cs
  apply hn
  refine ⟨[s,u,w,v,z,y],rfl,?_⟩
  simp only [RainbowPath,walk,pathColors,G.color_symm s u,cuw,cwv,czy]
  finish_path

theorem square_low_neighbor {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hp : G.Proper)
    (hn : ¬ G.HasFive) {v x y z w : V} (hv : G.High v)
    (sq : G.RainbowSquare v x y z) (evw : G.adj v w = true)
    (fresh : G.color v w ∉ G.pathColors [v,x,y,z,v]) :
    G.deg w ≤ 4 ∧ ∀ u, G.adj u w = true → 6 ≤ G.deg u → u = v := by
  obtain ⟨_, hall, hdeg⟩ := G.square_neighbor hb hk hp hn sq evw fresh
  refine ⟨Nat.le_trans hdeg (by decide), ?_⟩
  intro u euw hhigh
  apply Classical.byContradiction
  intro huv
  have ewu := G.flip euw
  rcases (hall ewu huv).2 with cu | cu
  · have hh := G.square_second_le_four_first hb hk hp hn hv sq evw fresh ewu huv cu
    omega
  · obtain ⟨nd, ⟨evx, exy, eyz, ezv, _⟩, cn⟩ := sq
    have es1 := G.flip ezv
    have es2 := G.flip eyz
    have es3 := G.flip exy
    have es4 := G.flip evx
    have c1 := G.color_symm v z
    have c2 := G.color_symm z y
    have c3 := G.color_symm y x
    have c4 := G.color_symm x v
    have fn : G.color v w ∉ G.pathColors [v,z,y,x,v] := by
      simp only [pathColors,c1,c2,c3,c4,List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh ⊢
      exact ⟨fresh.2.2.2,fresh.2.2.1,fresh.2.1,fresh.1⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,not_false_eq_true,and_true] at nd
    obtain ⟨⟨vx,vy,vz⟩,⟨xy,xz⟩,yz⟩ := nd
    simp only [pathColors,c1,c2,c3,c4,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
       not_or,List.nodup_nil,not_false_eq_true,and_true] at cn
    obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := cn
    have sr : G.RainbowSquare v z y x := by
      simp only [RainbowSquare,walk,pathColors,c1,c2,c3,c4]
      finish_path
    have cr : G.color w u = G.color z y := cu.trans c2.symm
    have hh := G.square_second_le_four_first hb hk hp hn hv sr evw fn ewu huv cr
    omega

end Graph
end RainbowFive
