import RainbowFive.Basic

namespace RainbowFive
namespace Graph

variable {V : Type} (G : Graph V)

/-- The neighbors reached by a color absent from the palette. -/
def freshNeighbors (v : V) (cs : List Nat) : List V :=
  (G.neighbors v).filter (fun w => !cs.contains (G.color v w))

theorem mem_freshNeighbors {v w : V} {cs : List Nat} :
    w ∈ G.freshNeighbors v cs ↔ G.adj v w = true ∧ G.color v w ∉ cs := by
  simp [freshNeighbors, G.mem_neighbors]

theorem nodup_freshNeighbors (v : V) (cs : List Nat) :
    (G.freshNeighbors v cs).Nodup := (G.nodup_neighbors v).filter _

private theorem palette_length_le_of_nodup_contained {l r : List Nat}
    (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
    have ha := hs a (List.mem_cons_self _ _)
    have hlen := List.length_erase_of_mem ha
    have hlt : 0 < r.length := List.length_pos_of_mem ha
    have hsub : ∀ x ∈ t, x ∈ r.erase a := by
      intro x hx
      have hh : x ≠ a := fun e => hne (e ▸ hx)
      exact (List.mem_erase_of_ne hh).mpr (hs x (List.mem_cons_of_mem _ hx))
    have hb := ih ht hsub
    simp only [List.length_cons]
    omega

private theorem palette_split_filter {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter (fun x => !(p x))).length + (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.filter_cons,h] <;> omega

/-- At most one neighbor per palette entry is lost by removing used colors. -/
theorem deg_le_freshNeighbors_add (hp : G.Proper) (v : V) (cs : List Nat) :
    G.deg v ≤ (G.freshNeighbors v cs).length + cs.length := by
  let p := fun w => cs.contains (G.color v w)
  let used := (G.neighbors v).filter p
  have hud : used.Nodup := (G.nodup_neighbors v).filter _
  have hud' : (used.map (G.color v)).Nodup := by
    change (used.map (G.color v)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    apply hud.imp_of_mem
    intro x y hx hy hne
    exact G.color_ne hp
      (G.mem_neighbors.mp (List.mem_filter.mp hx).1)
      (G.mem_neighbors.mp (List.mem_filter.mp hy).1) hne
  have hlen : used.length ≤ cs.length := by
    rw [← List.length_map (f := G.color v)]
    apply palette_length_le_of_nodup_contained hud'
    intro c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    have hhit : cs.contains (G.color v w) = true := (List.mem_filter.mp hw).2
    simpa using hhit
  have heq : G.deg v = (G.freshNeighbors v cs).length + used.length :=
    palette_split_filter (G.neighbors v) p
  omega

end Graph
end RainbowFive
