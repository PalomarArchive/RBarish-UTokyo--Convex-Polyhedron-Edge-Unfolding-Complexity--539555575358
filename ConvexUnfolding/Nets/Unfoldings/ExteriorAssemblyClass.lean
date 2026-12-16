module
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyAnchors
public import ConvexUnfolding.Nets.TheoremT.PairIndexing
public import ConvexUnfolding.Nets.Strong.PairClasses

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Same-side exterior records share an actual X2 assembly
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.AssemblyFaces
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development.AssemblyGraph
noncomputable section

theorem reachable_same_assembly (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true)
    (a b : Nat) (ha : a<1800) (hb : b<1800) (h : Reach (Adj (localPairs e)) a b) :
    PairClasses.SameAsm N e (actIdx N (phiN N a)) (actIdx N (phiN N b)) := by
  have hd1 : decode 1 e=true := by rwa [decode_indep N hN] at hd
  obtain ⟨parts,hs⟩ := decoded_asmLocal e hd1
  have hu : ufTreeParts 1800 (List.range 1800) (localPairs e)=some parts := by
    unfold asmLocal at hs
    split at hs
    · cases hs
    next ps he =>
      split at hs
      · cases hs; exact he
      · cases hs
  obtain ⟨rep,_,hJ,hG⟩ := PropW.TreeCert.uf_some_J _ _ _ (localPairs_lt e) _ hu
  have hidx : partIdx parts a=partIdx parts b := by
    rw [hG]
    exact (partIdx_eq_iff _ _ _ _ (List.mem_range.mpr ha) (List.mem_range.mpr hb)).mpr ((hJ.2 a b ha hb).mpr h)
  let i := partIdx parts a
  let part := parts.getD i []
  obtain ⟨hi,hma⟩ : i<parts.length ∧ a∈part := by
    dsimp [i,part]; rw [hG]
    exact X1H.mem_partIdx _ _ List.nodup_range a (List.mem_range.mpr ha)
  have hmb : b∈part := by
    dsimp [part,i]; rw [hidx,hG]
    exact (X1H.mem_partIdx _ _ List.nodup_range b (List.mem_range.mpr hb)).2
  let τ := fun i => actIdx N (phiN N i)
  let image := fun (p : List Nat) => ((p.map τ).mergeSort (fun a b => decide (a≤b)),
    (localPairs e).map (fun q => (τ q.1,τ q.2)))
  refine ⟨parts.map image,?_,image part,List.mem_map.mpr ⟨part,getD_mem_of_lt parts i [] hi,rfl⟩,?_,?_⟩
  · rw [asmData_local N hN e,hs]; rfl
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨a,hma,rfl⟩)
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨b,hmb,rfl⟩)

theorem exterior_record_id (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (g : Nat) (hg : g<1797) :
    FwdB2.mfOf (Labels.mesh x) M (exteriorTreeFace x M g)=actIdx (srcN x) (phiN (srcN x) (g+3)) := by
  rw [phiN_add3]
  have hlen := (PropW.BodyView.body_faces coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).1
  exact (hr.2.2.2.2.2.2.2.1 _ (by rw [hlen]; apply PropW.BodyView.actIdx_lt; unfold nFaces; omega)).2

theorem separated_flags (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M)) (e : W)
    (hd : decode (srcN x) e=true) (a b : Nat) (ha : a<1797) (hb : b<1797) :
    let f := fun g => FwdB2.mfOf (Labels.mesh x) M (exteriorTreeFace x M g)
    ¬PairClasses.SameAsm (srcN x) e (f a) (f b) → inBOf (srcN x) e a≠inBOf (srcN x) e b := by
  intro f hsep heq
  have hn := Val.srcN_pos x src hx
  have h1 := exterior_anchor _ hn e hd a ha
  have h2 := exterior_anchor _ hn e hd b hb
  rw [heq] at h1
  have path := reach_trans (reach_symm (adj_symm _) h1) h2
  apply hsep
  dsimp only [f]
  rw [exterior_record_id x src hx M hr a ha,exterior_record_id x src hx M hr b hb]
  exact reachable_same_assembly _ hn e hd _ _ (by omega) (by omega) path

#print axioms separated_flags
end
end ConvexUnfolding.SectionK.AssemblyFaces
