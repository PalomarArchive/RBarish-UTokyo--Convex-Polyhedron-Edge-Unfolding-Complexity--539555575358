module
public import ConvexUnfolding.Nets.Tables.DecodeBeforeD2
public import ConvexUnfolding.Input.BinaryHullSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# D5 connects every upper face to one upper port using only upper hinges

The three distinct port labels exhaust the roots of the upper forest. Paths
read from these labels stay in the subgraph of selected upper hinges.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered

theorem upper_port_reach_beforeD2 (N : Nat) (hN : 0 < N) (e : List Bool)
    (hd : DecodeBeforeD2 N e) (f : Nat) (hf : f < 561) :
    ∃ i, i < 3 ∧ Reach (Adj (selEdges N e upperV)) (I0 (portIdx i)).1 f := by
  let es := selEdges N e upperV
  let lab := labels 1797 es
  let rs := roots 1797 upperV lab
  obtain ⟨_, _, _, _, hparts, ⟨h01,h02,h12⟩, _⟩ := hd
  obtain ⟨hstable,hlen⟩ := treeParts_stable hparts
  have hinv := labels_inv 1797 es
  have hmem : ∀ q, q < 561 → labAt lab q ∈ rs := by
    intro q hq
    have hin := reach_inside (V := upperV) (fun p hp => by
      obtain ⟨_,_,_,_,_,rfl,h1,h2⟩ := sel_nonport N e upperV p hp
      exact ⟨h1,h2⟩) (hinv q)
    have hsmall : labAt lab q < 561 := by
      rcases hin with he | h
      · rwa [← he]
      · exact of_decide_eq_true h
    exact mem_roots.mpr ⟨by omega, decide_eq_true hsmall, label_idem hinv hstable q⟩
  have hp : ∀ i, i < 3 → poFace N i < 561 := by
    intro i hi
    rw [poFace_eq N hN i hi]
    exact port_faces_upper i hi
  have he := BinaryTarget.three_members rs hlen
    (labAt lab (poFace N 0)) (labAt lab (poFace N 1)) (labAt lab (poFace N 2)) (labAt lab f)
    h01 h02 h12 (hmem _ (hp 0 (by decide))) (hmem _ (hp 1 (by decide)))
    (hmem _ (hp 2 (by decide))) (hmem f hf)
  have reachPort : ∀ i, i < 3 → labAt lab f = labAt lab (poFace N i) →
      Reach (Adj es) (I0 (portIdx i)).1 f := by
    intro i hi h
    have pp := reach_of_label hinv h.symm
    rwa [poFace_eq N hN i hi] at pp
  rcases he with h | h | h
  · exact ⟨0,by decide,reachPort 0 (by decide) h⟩
  · exact ⟨1,by decide,reachPort 1 (by decide) h⟩
  · exact ⟨2,by decide,reachPort 2 (by decide) h⟩

theorem upper_selected_witness (N : Nat) (e : List Bool) (i j : Nat)
    (h : Adj (selEdges N e upperV) i j) :
    ∃ z, z<2697 ∧ bit e z=true ∧ isPortB (E0 z)=false ∧
      (I0 z).1<561 ∧ (I0 z).2<561 ∧ Joins (I0 z) i j := by
  rcases h with hh | hh
  · obtain ⟨z,hz,hb,hnp,_,hp,hf,hg⟩ := sel_nonport N e upperV (i,j) hh
    exact ⟨z,hz,hb,hnp,of_decide_eq_true hf,of_decide_eq_true hg,
      Or.inl ⟨congrArg Prod.fst hp.symm,congrArg Prod.snd hp.symm⟩⟩
  · obtain ⟨z,hz,hb,hnp,_,hp,hf,hg⟩ := sel_nonport N e upperV (j,i) hh
    exact ⟨z,hz,hb,hnp,of_decide_eq_true hf,of_decide_eq_true hg,
      Or.inr ⟨congrArg Prod.fst hp.symm,congrArg Prod.snd hp.symm⟩⟩

end ConvexUnfolding.SectionJ.TheoremT.SourcePhase

#print axioms ConvexUnfolding.SectionJ.TheoremT.SourcePhase.upper_port_reach_beforeD2
