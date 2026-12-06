import RainbowFive.Counting
import RainbowFive.Local

namespace RainbowFive
namespace Graph

variable {V : Type} (G : Graph V)

variable [DecidableEq V]

theorem has_five_from_local_groups {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hp : G.Proper)
    (hne : G.vertices ≠ []) (havg : 5 * G.vertices.length ≤ G.degreeSum)
    (groups : ∀ K : Graph V, K.Bipartite side → K.K23Free → K.Proper → (¬ K.HasFive) →
        (∀ v ∈ K.vertices, 3 ≤ K.deg v) → ∀ v ∈ K.vertices, K.High v → ∃ L, K.GoodGroup v L) :
    G.HasFive := by
  classical
  apply Classical.byContradiction
  intro hn
  let P (K : Graph V) := K.Bipartite side ∧ K.K23Free ∧ K.Proper ∧ ¬ K.HasFive
  have preserve : ∀ K v, P K → P (K.erase v) := by
    intro K v hK
    exact ⟨K.bipartite_erase hK.1 v, K.k23Free_erase hK.2.1 v,
      K.proper_erase hK.2.2.1 v, K.noFive_erase hK.2.2.2 v⟩
  obtain ⟨K, ⟨hbK,hkK,hpK,hnK⟩,hneK,havgK,hminK⟩ :=
    exists_min_degree_three preserve G ⟨hb,hk,hp,hn⟩ hne havg
  have gs (v : V) (h : v ∈ K.vertices ∧ K.High v) : ∃ L, K.GoodGroup v L :=
    groups K hbK hkK hpK hnK hminK v h.1 h.2
  let L (v : V) : List V := if h : v ∈ K.vertices ∧ K.High v then Classical.choose (gs v h) else []
  have hL : ∀ v ∈ K.vertices, 6 ≤ K.deg v → K.GoodGroup v (L v) := by
    intro v hv hh
    have hh' : v ∈ K.vertices ∧ K.High v := ⟨hv,hh⟩
    simp only [L,dif_pos hh']
    exact Classical.choose_spec (gs v hh')
  have hfive := degree_five_of_groups_and_average K havgK L hL
  exact hnK (K.min_five_has_five hbK hkK hpK hneK (fun v hv => Nat.le_of_eq (hfive v hv).symm))

/-- Every proper coloring of a nonempty finite bipartite, K₂,₃-free graph
of average degree at least five has a five-edge rainbow simple path. -/
theorem rainbow_five_of_average {side : V → Bool}
    (hb : G.Bipartite side) (hk : G.K23Free) (hp : G.Proper)
    (hne : G.vertices ≠ []) (havg : 5 * G.vertices.length ≤ G.degreeSum) : G.HasFive :=
  G.has_five_from_local_groups hb hk hp hne havg
    (fun K b k p n d _ hv hh => K.exists_good_group b k p n d hv hh)

end Graph
end RainbowFive
