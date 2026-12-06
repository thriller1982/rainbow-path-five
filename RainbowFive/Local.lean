import RainbowFive.Palette
import RainbowFive.UnifiedCase

namespace RainbowFive
namespace Graph

variable {V : Type} (G : Graph V)

def GoodGroup (v : V) (L : List V) : Prop :=
  L.Nodup ∧ G.deg v ≤ L.length + 4 ∧
  ∀ w ∈ L, G.adj v w = true ∧ G.deg w ≤ 4 ∧
    ∀ u, G.adj u w = true → 6 ≤ G.deg u → u = v

theorem group_of_square {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free)
    (hp : G.Proper) (hn : ¬ G.HasFive) {v : V} (hv : G.High v)
    (hs : G.InRainbowSquare v) : ∃ L, G.GoodGroup v L := by
  obtain ⟨x,y,z,hsq⟩ := hs
  let cs := G.pathColors [v,x,y,z,v]
  refine ⟨G.freshNeighbors v cs, G.nodup_freshNeighbors v cs,
    G.deg_le_freshNeighbors_add hp v cs, ?_⟩
  intro w hw
  obtain ⟨ha, hf⟩ := G.mem_freshNeighbors.mp hw
  exact ⟨ha,G.square_low_neighbor hb hk hp hn hv hsq ha hf⟩


theorem group_without_square {side : V → Bool} (hb : G.Bipartite side)
    (hp : G.Proper) (hn : ¬ G.HasFive) (hd : ∀ t ∈ G.vertices, 3 ≤ G.deg t)
    {v : V} (hv0 : v ∈ G.vertices) (hv : G.High v)
    (hs : ¬ G.InRainbowSquare v) : ∃ L, G.GoodGroup v L := by
  obtain ⟨x,y,z,path⟩ := G.exists_three hb hp hd hv0
  let cs := G.pathColors [v,x,y,z]
  have hl := G.deg_le_freshNeighbors_add hp v cs
  change G.deg v ≤ (G.freshNeighbors v cs).length + 3 at hl
  refine ⟨G.freshNeighbors v cs, G.nodup_freshNeighbors v cs, ?_, ?_⟩
  · omega
  · intro w hw
    obtain ⟨ha,hf⟩ := G.mem_freshNeighbors.mp hw
    exact ⟨ha,G.no_square_low_neighbor hb hp hn hd hv hs path ha hf⟩

theorem exists_good_group {side : V → Bool} (hb : G.Bipartite side) (hk : G.K23Free)
    (hp : G.Proper) (hn : ¬ G.HasFive) (hd : ∀ t ∈ G.vertices, 3 ≤ G.deg t)
    {v : V} (hv0 : v ∈ G.vertices) (hv : G.High v) : ∃ L, G.GoodGroup v L := by
  classical
  by_cases h : G.InRainbowSquare v
  · exact G.group_of_square hb hk hp hn hv h
  · exact G.group_without_square hb hp hn hd hv0 hv h

end Graph
end RainbowFive
