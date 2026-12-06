import Init

namespace RainbowFive

structure Graph (V : Type) where
  vertices : List V
  nodup_vertices : vertices.Nodup
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false
  ends : ∀ {u v}, adj u v = true → u ∈ vertices ∧ v ∈ vertices
  color : V → V → Nat
  color_symm : ∀ u v, color u v = color v u

namespace Graph

variable {V : Type} (G : Graph V)

def neighbors (v : V) : List V := G.vertices.filter (G.adj v)
def deg (v : V) : Nat := (G.neighbors v).length
def degreeSum : Nat := (G.vertices.map G.deg).sum

theorem mem_neighbors {v x : V} : x ∈ G.neighbors v ↔ G.adj v x = true := by
  simp only [neighbors, List.mem_filter]
  exact ⟨And.right, fun h => ⟨(G.ends h).2, h⟩⟩

theorem nodup_neighbors (v : V) : (G.neighbors v).Nodup :=
  List.Pairwise.sublist (List.filter_sublist (p := G.adj v) G.vertices) G.nodup_vertices

theorem flip {v x : V} (h : G.adj v x = true) : G.adj x v = true :=
  (G.symm x v).trans h

theorem ne_of_adj {v x : V} (h : G.adj v x = true) : v ≠ x := by
  intro e
  subst x
  rw [G.loopless] at h
  contradiction

def Bipartite (side : V → Bool) : Prop :=
  ∀ {u v}, G.adj u v = true → side u ≠ side v

def K23Free : Prop :=
  ∀ {v y x z w : V}, v ≠ y → x ≠ z → x ≠ w → z ≠ w →
  G.adj v x = true → G.adj v z = true → G.adj v w = true →
  G.adj y x = true → G.adj y z = true → G.adj y w = true → False

def Proper : Prop :=
  ∀ {v x y}, G.adj v x = true → G.adj v y = true → G.color v x = G.color v y → x = y

def walk : List V → Prop
  | [] => True
  | [_] => True
  | v :: w :: tail => G.adj v w = true ∧ walk (w :: tail)

def pathColors : List V → List Nat
  | [] => []
  | [_] => []
  | v :: w :: tail => G.color v w :: pathColors (w :: tail)

def RainbowPath (p : List V) : Prop :=
  p.Nodup ∧ G.walk p ∧ (G.pathColors p).Nodup

def HasFive : Prop := ∃ p, p.length = 6 ∧ G.RainbowPath p

def RainbowSquare (v x y z : V) : Prop :=
  [v,x,y,z].Nodup ∧ G.walk [v,x,y,z,v] ∧ (G.pathColors [v,x,y,z,v]).Nodup

def InRainbowSquare (v : V) : Prop :=
  ∃ x y z, G.RainbowSquare v x y z

def High (v : V) : Prop := 6 ≤ G.deg v

theorem bip2 {side : V → Bool} (hb : G.Bipartite side) {u v w : V}
    (hu : G.adj u v = true) (hv : G.adj v w = true) : side u = side w := by
  have h1 := hb hu
  have h2 := hb hv
  cases e1 : side u <;> cases e2 : side v <;> cases e3 : side w <;> simp_all

theorem color_ne {v x y : V} (hp : G.Proper)
    (hx : G.adj v x = true) (hy : G.adj v y = true) (hn : x ≠ y) :
    G.color v x ≠ G.color v y := fun he => hn (hp hx hy he)

variable [DecidableEq V]

def erase (v : V) : Graph V where
  vertices := G.vertices.filter (fun x => x != v)
  nodup_vertices := List.Pairwise.sublist (List.filter_sublist (p := fun x => x != v) G.vertices) G.nodup_vertices
  adj x y := G.adj x y && (x != v) && (y != v)
  symm x y := by
    change (G.adj x y && (x != v) && (y != v)) = (G.adj y x && (y != v) && (x != v))
    rw [G.symm x y]
    cases h : G.adj y x <;> cases a : (x != v) <;> cases b : (y != v) <;> rfl
  loopless x := by simp [G.loopless]
  ends := by
    intro x y he
    simp only [Bool.and_eq_true] at he
    exact ⟨List.mem_filter.mpr ⟨(G.ends he.1.1).1, he.1.2⟩,
      List.mem_filter.mpr ⟨(G.ends he.1.1).2, he.2⟩⟩
  color := G.color
  color_symm := G.color_symm

@[simp] theorem erase_adj {v x y : V} :
    (G.erase v).adj x y = true ↔ G.adj x y = true ∧ x ≠ v ∧ y ≠ v := by
  simp [erase, and_assoc]

@[simp] theorem erase_vertices (v : V) :
    (G.erase v).vertices = G.vertices.filter (fun x => x != v) := rfl

@[simp] theorem erase_color (v x y : V) : (G.erase v).color x y = G.color x y := rfl

theorem walk_of_erase (v : V) : ∀ {p}, (G.erase v).walk p → G.walk p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: w :: tail, hp => ⟨(G.erase_adj.mp hp.1).1, walk_of_erase v (p := w :: tail) hp.2⟩

theorem pathColors_erase (v : V) : ∀ p : List V, (G.erase v).pathColors p = G.pathColors p
  | [] => rfl
  | [_] => rfl
  | x :: y :: tail => by simp [pathColors, pathColors_erase v (y :: tail)]

theorem noFive_erase (h : ¬ G.HasFive) (v : V) : ¬ (G.erase v).HasFive := by
  intro ⟨p, len, hn, hw, hc⟩
  rw [G.pathColors_erase v p] at hc
  exact h ⟨p, len, hn, G.walk_of_erase v hw, hc⟩

theorem bipartite_erase {side : V → Bool} (h : G.Bipartite side) (v : V) :
    (G.erase v).Bipartite side := fun ha => h (G.erase_adj.mp ha).1

theorem proper_erase (h : G.Proper) (v : V) : (G.erase v).Proper :=
  fun hx hy hc => h (G.erase_adj.mp hx).1 (G.erase_adj.mp hy).1 hc

theorem k23Free_erase (h : G.K23Free) (v : V) : (G.erase v).K23Free :=
  fun hn a b c e f g j k l =>
    h hn a b c (G.erase_adj.mp e).1 (G.erase_adj.mp f).1 (G.erase_adj.mp g).1
      (G.erase_adj.mp j).1 (G.erase_adj.mp k).1 (G.erase_adj.mp l).1

end Graph
end RainbowFive
