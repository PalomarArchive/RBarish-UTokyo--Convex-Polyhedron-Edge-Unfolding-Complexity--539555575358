module
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyAnchors

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Assembly of the three baseline disks

D4 connects every face of each baseline disk. The three specific D1 edges
lead from the disks to the exterior faces of the two upper source ports.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.AssemblyFaces

private theorem one_baseline (N : Nat) (e : W) (hd : decode N e=true) (b : Nat × Nat)
    (hb : b∈baselineRows) (u v : Nat) (hu : inBaseline b u=true) (hv : inBaseline b v=true) :
    Reach (Adj (selEdges N e allV)) u v := by
  let V := inBaseline b
  let es := selEdges N e V
  let lab := labels 1797 es
  have test : baselineRows.all (fun j => treeParts 1797 (inBaseline j)
      (selEdges N e (inBaseline j))==some 1)=true := by
    unfold decode at hd
    simp only [Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1.1.2
  have htree : treeParts 1797 V es=some 1 := beq_iff_eq.mp (List.all_eq_true.mp test _ hb)
  obtain ⟨hs,hroots⟩ := treeParts_stable htree
  obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp hroots
  have hi : LabInv es lab := labels_inv 1797 es
  have root (q : Nat) (hq : V q=true) : labAt lab q=r := by
    have hvv : ∀ p, p∈es → V p.1=true ∧ V p.2=true := by
      intro p hp
      obtain ⟨_,_,_,_,_,rfl,h1,h2⟩ := sel_nonport N e V p hp
      exact ⟨h1,h2⟩
    have hqv : V (labAt lab q)=true := (reach_inside hvv (hi q)).elim (fun he => he ▸ hq) id
    have hm := mem_roots.mpr ⟨inBaseline_lt b _ hqv,hqv,label_idem hi hs q⟩
    rw [hr] at hm
    simpa using hm
  have path := reach_of_label hi ((root u hu).trans (root v hv).symm)
  apply reach_mono (fun a d h => ?_) path
  have inc (p : Nat × Nat) (hp : p∈es) : p∈selEdges N e allV := by
    obtain ⟨z,hz,hbit,hp0,hpi,rfl,h1,h2⟩ := sel_nonport N e V p hp
    exact sel_of N e allV z hz hbit hp0 hpi (decide_eq_true (inBaseline_lt b _ h1))
      (decide_eq_true (inBaseline_lt b _ h2))
  exact h.elim (fun hm => Or.inl (inc _ hm)) (fun hm => Or.inr (inc _ hm))

private theorem required_pair (N : Nat) (e : W) (hd : decode N e=true) (w : Nat × Nat) (z : Nat)
    (hw : w∈required0) (idx : extEdgesLit.idxOf w=z) (hz : z<2697) (hnp : isPortB (E0 z)=false) :
    I0 z∈selEdges N e allV := by
  have req : required0.all (bitEdge N e)=true := by
    unfold decode at hd
    simp only [Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1.1.1.1.1.2
  have h := List.all_eq_true.mp req w hw
  rw [bitEdge_eq,idx] at h
  rw [X1H.selEdges_all]
  exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_range.mpr hz,by simp [h,hnp]⟩,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem checked_baselines :
    (0,78)∈baselineRows ∧ (1,79)∈baselineRows ∧ (2,148)∈baselineRows ∧
    inBaseline (0,78) 137=true ∧ inBaseline (0,78) 139=true ∧
    inBaseline (1,79) 143=true ∧ inBaseline (1,79) 141=true ∧
    inBaseline (2,148) 283=true ∧ inBaseline (2,148) 285=true ∧
    (0,9)∈required0 ∧ (1,6)∈required0 ∧ (2,6)∈required0 ∧
    extEdgesLit.idxOf (0,9)=4 ∧ extEdgesLit.idxOf (1,6)=16 ∧ extEdgesLit.idxOf (2,6)=25 ∧
    isPortB (E0 4)=false ∧ isPortB (E0 16)=false ∧ isPortB (E0 25)=false ∧
    I0 4=(137,286) ∧ I0 16=(143,281) ∧ I0 25=(281,283) ∧
    bridgeFace 2=286 ∧ bridgeFace 1=281 := by decide +kernel

theorem fixed_baseline_flags (N : Nat) (hn : 0<N) (e : W) (hd : decode N e=true) :
    inBOf N e 139=false ∧ inBOf N e 141=false ∧ inBOf N e 285=false ∧ inBOf N e 286=false := by
  obtain ⟨r0,r1,r2,a0,b0,a1,b1,a2,b2,w0,w1,w2,i0,i1,i2,p0,p1,p2,f0,f1,f2,c2,c1⟩ := checked_baselines
  have h0 := required_pair N e hd _ _ w0 i0 (by decide) p0
  have h1 := required_pair N e hd _ _ w1 i1 (by decide) p1
  have h2 := required_pair N e hd _ _ w2 i2 (by decide) p2
  rw [f0] at h0
  rw [f1] at h1
  rw [f2] at h2
  refine ⟨port_flag N hn e hd 139 2 (by decide) (by decide) ?_,port_flag N hn e hd 141 1 (by decide) (by decide) ?_,
    port_flag N hn e hd 285 1 (by decide) (by decide) ?_,port_flag N hn e hd 286 2 (by decide) (by decide) ?_⟩
  · rw [c2]; exact reach_trans (reach_single (Or.inr h0)) (one_baseline N e hd _ r0 _ _ a0 b0)
  · rw [c1]; exact reach_trans (reach_single (Or.inr h1)) (one_baseline N e hd _ r1 _ _ a1 b1)
  · rw [c1]; exact reach_trans (reach_single (Or.inl h2)) (one_baseline N e hd _ r2 _ _ a2 b2)
  · rw [c2]; exact .refl

#print axioms fixed_baseline_flags
end ConvexUnfolding.SectionK.MixedFaces
