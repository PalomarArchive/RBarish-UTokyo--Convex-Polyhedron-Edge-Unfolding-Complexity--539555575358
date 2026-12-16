module

public import ConvexUnfolding.Nets.Tables.SaturationBoundaryCard
public import ConvexUnfolding.Nets.Tables.SaturationBoundaryReach

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Port separation and one rim per lower component

Full-tree connectivity covers all exterior components by the three ports
and all lower components by the six rim hinges. The exact component counts
give uniqueness. Connectivity inside the upper subgraph implies
connectivity inside the whole exterior subgraph.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

theorem fullTree_rims_unique (N : Nat) (hN : 1≤N) (e s : List Bool)
    (ht : FullTree N 1797 2697 (extEnds N) e s)
    (hL : treeParts 1797 lowerV (selEdges N e lowerV)=some 6) :
    let ll := labels 1797 (selEdges N e lowerV)
    (roots 1797 lowerV ll).all (fun r =>
      ((List.range 6).filter (fun a => labAt ll (lowerRim N a)==r)).length==1)=true := by
  intro ll
  obtain ⟨hstable,hlen⟩ := treeParts_stable hL
  apply List.all_eq_true.mpr
  intro r hr
  apply beq_iff_eq.mpr
  apply boundary_fiber_one (roots 1797 lowerV ll) 6 (fun a => labAt ll (lowerRim N a))
    (roots_nodup _ _ _) hlen _ r hr
  intro v hv
  obtain ⟨hv0,hvl,hfix⟩ := mem_roots.mp hv
  obtain ⟨a,ha,he⟩ := fullTree_rim_labels N hN e s ht hstable v hv0 hvl
  exact ⟨a,ha,he.trans hfix⟩

theorem fullTree_upper_ports_distinct (N : Nat) (hN : 1≤N) (e s : List Bool)
    (ht : FullTree N 1797 2697 (extEnds N) e s)
    (hA : treeParts 1797 allV (selEdges N e allV)=some 3) :
    let lu := labels 1797 (selEdges N e upperV)
    labAt lu (poFace N 0)≠labAt lu (poFace N 1) ∧
    labAt lu (poFace N 0)≠labAt lu (poFace N 2) ∧
    labAt lu (poFace N 1)≠labAt lu (poFace N 2) := by
  intro lu
  let ea := selEdges N e allV
  let eu := selEdges N e upperV
  let la := labels 1797 ea
  let rs := roots 1797 allV la
  let f (a : Nat) := labAt la (poFace N a)
  obtain ⟨hstable,hlen⟩ := treeParts_stable hA
  have cover : ∀ r∈rs, ∃ a, a<3 ∧ f a=r := by
    intro r hr
    obtain ⟨hr0,_,hfix⟩ := mem_roots.mp hr
    obtain ⟨a,ha,he⟩ := fullTree_port_labels N hN e s ht hstable r hr0
    exact ⟨a,ha,he.trans hfix⟩
  have sub : eu ⊆ ea := by
    intro p hp
    obtain ⟨x,hx,hb,hnp,hpi,rfl,h0,h1⟩ := sel_nonport N e upperV p hp
    simp only [upperV,decide_eq_true_eq] at h0 h1
    exact sel_of N e allV x hx hb hnp hpi (by simp [allV]; omega) (by simp [allV]; omega)
  have inc (u v : Nat) (h : Adj eu u v) : Adj ea u v := h.elim (fun hp => Or.inl (sub hp))
    (fun hp => Or.inr (sub hp))
  have separate (a b : Nat) (ha : a<3) (hb : b<3) (hab : a≠b) :
      labAt lu (poFace N a)≠labAt lu (poFace N b) := by
    intro he
    have hu := reach_of_label (labels_inv 1797 eu) he
    have h := stable_reach hstable (reach_mono inc hu)
    exact hab (boundary_label_inj rs 3 f (roots_nodup _ _ _) hlen cover ha hb h)
  exact ⟨separate 0 1 (by decide) (by decide) (by decide),
    separate 0 2 (by decide) (by decide) (by decide),
    separate 1 2 (by decide) (by decide) (by decide)⟩

#print axioms fullTree_upper_ports_distinct
#print axioms fullTree_rims_unique
end ConvexUnfolding.SectionK.Saturation
