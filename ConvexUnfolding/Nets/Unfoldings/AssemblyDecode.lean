module

public import ConvexUnfolding.Nets.Unfoldings.AssemblyGraph

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Decoding supplies the successful fixed-assembly data

Two explicit component roots, their reachability, and the inherited selected
edge count determine the successful union-find run and every boundary test.
No enumeration over exterior masks is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.AssemblyGraph

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.PropW.TreeCert

theorem decoded_asmLocal (e : List Bool) (hd : decode 1 e=true) :
    ∃ parts, asmLocal e=some parts := by
  obtain ⟨L,h0,h1,h2,hvals,hle,hst,hreach,hlen⟩ := decoded_components e hd
  have hlt := localPairs_lt e
  have hLL : ∀ q, L (L q)=L q := by
    intro q
    rcases hvals q with h|h
    · rw [h,h0]
    · rw [h,h2]
  have hiff : ∀ u v, u<1800 → v<1800 →
      (Reach (Adj (localPairs e)) u v ↔ L u=L v) := by
    intro u v hu hv
    refine ⟨label_of_reach _ L hst,fun he => ?_⟩
    have hrev := reach_symm (adj_symm _) (hreach v hv)
    rw [← he] at hrev
    exact reach_trans (hreach u hu) hrev
  let rep := (qfRun (List.range 1800) (localPairs e)).1
  have hJ : J 1800 rep (localPairs e) := J_final 1800 (localPairs e) hlt
  have hsame : ∀ u v, u∈List.range 1800 → v∈List.range 1800 →
      (ufFind rep u=ufFind rep v ↔ L u=L v) := by
    intro u v hu hv
    rw [hJ.2 u v (List.mem_range.mp hu) (List.mem_range.mp hv),
      hiff u v (List.mem_range.mp hu) (List.mem_range.mp hv)]
  have hmin : minima (ufFind rep) (List.range 1800)=
      (List.range 1800).filter (fun q => L q==q) := by
    rw [minima_congr (ufFind rep) L (List.range 1800) hsame]
    unfold minima
    apply List.filter_congr
    intro f hf
    apply Bool.eq_iff_iff.mpr
    rw [isMin_iff]
    simp only [beq_iff_eq]
    constructor
    · intro H
      apply Classical.byContradiction
      intro hne
      have hf' := List.mem_range.mp hf
      exact H (L f) (List.mem_range.mpr (by have := hle f; omega))
        (by have := hle f; omega) (hLL f)
    · intro he g hg hgf hL
      have := hle g
      omega
  have hpred : (fun q => L q==q)=(fun q => q==0 || q==2) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Bool.or_eq_true]
    constructor
    · intro he
      rcases hvals q with h|h
      · exact Or.inl (he.symm.trans h)
      · exact Or.inr (he.symm.trans h)
    · rintro (rfl|rfl)
      · exact h0
      · exact h2
  have hroots : minima (ufFind rep) (List.range 1800)=[0,2] := by
    rw [hmin,hpred]
    decide +kernel
  have hc := qf_count 1800 (List.range 1800) List.nodup_range
    (fun v hv => List.mem_range.mp hv) (localPairs e) [] (List.range 1800)
    (fun p hp => ⟨List.mem_range.mpr (hlt p hp).1,List.mem_range.mpr (hlt p hp).2⟩) (J_init 1800)
  rw [minima_range 1800 (List.range 1800) (fun v hv => List.mem_range.mp hv),List.length_range] at hc
  change (minima (ufFind rep) (List.range 1800)).length+(localPairs e).length=
    1800+(qfRun (List.range 1800) (localPairs e)).2 at hc
  rw [hroots,hlen] at hc
  have hz : (qfRun (List.range 1800) (localPairs e)).2=0 := by simpa using hc.symm
  have hrun : ufRun (List.range 1800) (localPairs e)=some rep := by
    rw [uf_qf,ite_eq_left hz]
  let parts := ufGroups (List.range 1800) rep
  have hu : ufTreeParts 1800 (List.range 1800) (localPairs e)=some parts := by
    unfold ufTreeParts
    rw [hrun]
    rfl
  have hplen : parts.length=2 := by
    simp only [parts,ufGroups,List.length_map,hroots,List.length_cons,List.length_nil]
  have hp01 : partIdx parts 0=partIdx parts 1 := by
    apply (partIdx_eq_iff (List.range 1800) rep 0 1 (by simp) (by simp)).mpr
    apply (hsame 0 1 (by simp) (by simp)).mpr
    rw [h0,h1]
  have hp02 : partIdx parts 0≠partIdx parts 2 := by
    intro he
    have hrep := (partIdx_eq_iff (List.range 1800) rep 0 2 (by simp) (by simp)).mp he
    have hL := (hsame 0 2 (by simp) (by simp)).mp hrep
    rw [h0,h2] at hL
    omega
  have hF := frame_incidence 1 (by decide)
  have hD := decode_sound (N:=1) (by decide) e hd
  have hP : Adj (localPairs e) 2 (portOuter 1 0) := by
    apply selected_adjacency e (port 1 0) 2 (portOuter 1 0) (hF.1 0 (by decide)).1 (hD.2.1 0 (by decide))
    simpa only [portFace,ite_true] using (hF.1 0 (by decide)).2.1
  have hportEq : portOuter 1 0=(I0 0).1+3 := by
    unfold portOuter
    rw [extEnds_port 1 0 (by decide) (by decide)]
    rfl
  have hp2p : partIdx parts 2=partIdx parts ((I0 0).1+3) := by
    rw [← hportEq]
    have hpIn : portOuter 1 0∈List.range 1800 := List.mem_range.mpr (hF.1 0 (by decide)).2.2.2
    apply (partIdx_eq_iff (List.range 1800) rep 2 _ (by simp) hpIn).mpr
    exact (hJ.2 2 _ (by decide) (hF.1 0 (by decide)).2.2.2).mpr (reach_single hP)
  refine ⟨parts,?_⟩
  unfold asmLocal
  rw [hu]
  have hb : (parts.length==2 && partIdx parts 0==partIdx parts 1 &&
      partIdx parts 2==partIdx parts ((I0 0).1+3) && partIdx parts 0!=partIdx parts 2)=true := by
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨⟨⟨hplen,hp01⟩,hp2p⟩,hp02⟩
  exact ite_eq_left hb

/-- Every decoded exterior produces the fixed assembly list at every source size. -/
theorem decoded_asmData (N : Nat) (hN : 1≤N) (e : List Bool) (hd : decode N e=true) :
    ∃ l, asmData N e=some l := by
  rw [decode_indep N hN] at hd
  obtain ⟨parts,hp⟩ := decoded_asmLocal e hd
  rw [asmData_local N hN e,hp]
  exact ⟨_,rfl⟩

end ConvexUnfolding.SectionJ.Development.AssemblyGraph

#print axioms ConvexUnfolding.SectionJ.Development.AssemblyGraph.decoded_asmLocal
#print axioms ConvexUnfolding.SectionJ.Development.AssemblyGraph.decoded_asmData
