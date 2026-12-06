import RainbowFive.Density

namespace RainbowFive

def CubeVertex (n : Nat) := Fin n → Bool

def CubeAdjacent {n : Nat} (x y : CubeVertex n) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

def cubeParity : (n : Nat) → CubeVertex n → Bool
  | 0, _ => false
  | n+1, x => xor (x 0) (cubeParity n (fun i => x i.succ))

private theorem bool_common_opposite {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem cubeAdjacent_parity {n : Nat} {x y : CubeVertex n}
    (h : CubeAdjacent x y) : cubeParity n x ≠ cubeParity n y := by
  induction n with
  | zero =>
    obtain ⟨i,_,_⟩ := h
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨i,hi,rest⟩ := h
    revert hi rest
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi rest
      have tail : (fun k : Fin n => x k.succ) = (fun k : Fin n => y k.succ) := by
        funext k
        exact rest k.succ (fun e => Nat.noConfusion (congrArg Fin.val e))
      have hc : cubeParity n (fun k => x k.succ) = cubeParity n (fun k => y k.succ) :=
        congrArg (cubeParity n) tail
      simp only [cubeParity,hc]
      cases hx : x 0 <;> cases hy : y 0 <;>
        cases hh : cubeParity n (fun k => y k.succ) <;> simp_all
    · intro hi rest
      have head := rest 0 (fun e => Nat.noConfusion (congrArg Fin.val e))
      have tail : CubeAdjacent (fun k : Fin n => x k.succ) (fun k : Fin n => y k.succ) :=
        ⟨j,hi,fun k hk => rest k.succ (by simpa using hk)⟩
      have hc := ih tail
      simp only [cubeParity,head]
      cases hh : y 0 <;>
        cases hx : cubeParity n (fun k => x k.succ) <;>
        cases hy : cubeParity n (fun k => y k.succ) <;> simp_all

theorem cube_common_neighbors {n : Nat} {x y p q r : CubeVertex n}
    (xy : x ≠ y) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (xp : CubeAdjacent x p) (xq : CubeAdjacent x q) (xr : CubeAdjacent x r)
    (yp : CubeAdjacent y p) (yq : CubeAdjacent y q) (yr : CubeAdjacent y r) : False := by
  obtain ⟨i,xi,hxp⟩ := xp
  obtain ⟨j,yj,hyp⟩ := yp
  have ij : i ≠ j := by
    intro he
    subst j
    apply xy
    funext k
    by_cases hk : k = i
    · subst k
      exact bool_common_opposite xi yj
    · exact (hxp k hk).trans (hyp k hk).symm
  have dj : x j ≠ y j := (hxp j (Ne.symm ij)) ▸ fun he => yj he.symm
  have di : x i ≠ y i := (hyp i ij) ▸ xi
  have unique_same {a b : CubeVertex n} {k : Fin n} (ha : x k ≠ a k) (hb : x k ≠ b k)
      (ra : ∀ l, l ≠ k → x l = a l) (rb : ∀ l, l ≠ k → x l = b l) : a = b := by
    funext l
    by_cases hl : l = k
    · subst l
      exact bool_common_opposite (Ne.symm ha) (Ne.symm hb)
    · exact (ra l hl).symm.trans (rb l hl)
  have common_other {a : CubeVertex n} (pa : p ≠ a)
      (hxa : CubeAdjacent x a) (hya : CubeAdjacent y a) :
      x j ≠ a j ∧ ∀ l, l ≠ j → x l = a l := by
    obtain ⟨k,dx,rx⟩ := hxa
    obtain ⟨l,dy,ry⟩ := hya
    have ki : k ≠ i := by
      intro hk
      subst k
      exact pa (unique_same xi dx hxp rx)
    have kj : k = j := by
      apply Classical.byContradiction
      intro kj
      have yai : y i ≠ a i := by
        rw [← rx i (Ne.symm ki)]
        exact Ne.symm di
      have yaj : y j ≠ a j := by
        rw [← rx j (Ne.symm kj)]
        exact Ne.symm dj
      have il : i = l := by
        apply Classical.byContradiction; intro il
        exact yai (ry i il)
      have jl : j = l := by
        apply Classical.byContradiction; intro jl
        exact yaj (ry j jl)
      exact ij (il.trans jl.symm)
    subst k
    exact ⟨dx,rx⟩
  have hq := common_other pq xq yq
  have hr := common_other pr xr yr
  exact qr (unique_same hq.1 hr.1 hq.2 hr.2)

namespace Graph

variable {V : Type} (G : Graph V)

/-- An injective embedding of the listed vertices; edges need not be induced. -/
def IsCubeSubgraph {n : Nat} (label : V → CubeVertex n) : Prop :=
  (∀ {u v}, u ∈ G.vertices → v ∈ G.vertices → label u = label v → u = v) ∧
  ∀ {u v}, G.adj u v = true → CubeAdjacent (label u) (label v)

theorem cube_bipartite {n : Nat} {label : V → CubeVertex n}
    (emb : G.IsCubeSubgraph label) : G.Bipartite (fun v => cubeParity n (label v)) :=
  fun ha => cubeAdjacent_parity (emb.2 ha)

theorem cube_k23_free {n : Nat} {label : V → CubeVertex n}
    (emb : G.IsCubeSubgraph label) : G.K23Free := by
  intro v y x z w hvy hxz hxw hzw hvx hvz hvw hyx hyz hyw
  exact cube_common_neighbors (fun he => hvy (emb.1 (G.ends hvx).1 (G.ends hyx).1 he))
    (fun he => hxz (emb.1 (G.ends hvx).2 (G.ends hvz).2 he))
    (fun he => hxw (emb.1 (G.ends hvx).2 (G.ends hvw).2 he))
    (fun he => hzw (emb.1 (G.ends hvz).2 (G.ends hvw).2 he))
    (emb.2 hvx) (emb.2 hvz) (emb.2 hvw) (emb.2 hyx) (emb.2 hyz) (emb.2 hyw)

/-- The average-degree-five consequence for any hypercube subgraph. -/
theorem rainbow_five_in_cube [DecidableEq V] {n : Nat} {label : V → CubeVertex n}
    (emb : G.IsCubeSubgraph label) (hp : G.Proper)
    (hne : G.vertices ≠ []) (havg : 5 * G.vertices.length ≤ G.degreeSum) : G.HasFive :=
  G.rainbow_five_of_average (G.cube_bipartite emb) (G.cube_k23_free emb) hp hne havg

end Graph
end RainbowFive
