module

public import ConvexUnfolding.Nets.Canonical.WContactWeak
public import ConvexUnfolding.Nets.TheoremT.Statement
public import ConvexUnfolding.Nets.Strong.StrongTarget
public import ConvexUnfolding.Nets.Strong.StrongHypotheses

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Checker acceptance from all literal marked contacts in one unfolding
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.PropW

theorem w_tree_checked (I : DeterministicTreeChecker.Input) (hi : DeterministicTreeChecker.InputValid I)
    (X : Nat → Triangle Rat) (hX : Unfolding I X) (hs : StrongTreeChecker.StrongContact I X) :
    StrongTreeChecker.check I=true := by
  have hn (g : Nat) (h : g<I.length) : Nondegenerate (X g) :=
    metric_nondegenerate _ _ (spatialData_valid _ _ (hi.2.1 g h).2) (hi.2.1 g h).2.1
      (develops_realizes _ _ _ (hX.2.1 g h))
  have hd := w_weak_of_ordered_contacts I hi X hn (fun f g hf hgf => hs f g hf (by omega) (by omega))
  exact (StrongTreeChecker.check_correct (K:=Rat) I).mpr ⟨hi,X,hX.1,hX.2.1,hd,hs⟩

theorem w_mask_checked (m : Mesh) (mask : List Bool) (hm : MeshValid m) (hr : RouteValid m mask (traversal m mask))
    (ht : StrongTreeChecker.check (records m (traversal m mask))=true) : StrongTarget.check m mask=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(checkMesh_correct _).mpr hm,(checkRoute_correct _ _ _).mpr hr⟩,ht⟩

theorem w_assembly_checks (m : Mesh) (N : Nat) (e : Interface.W) (ps : List (List Nat)) (comb : WComb N e ps)
    (h : ∀ p∈ps, let M := Ext.viewMesh m N (Ext.retainedPairs N e) p; StrongTarget.check M.1 M.2=true) :
    Ext.x2 m N e=true ∧ Strong.Exterior.x2Plus m N e=true := by
  have hs : Strong.Exterior.x2Plus m N e=true := by
    obtain ⟨hp,hl,h01,h2,h0⟩ := comb
    unfold Strong.Exterior.x2Plus Ext.asmData
    simp only [hp]
    have hcond : (ps.length==2 && SectionI.ExteriorTest.UnionFind.partIdx ps 0==
        SectionI.ExteriorTest.UnionFind.partIdx ps 1 &&
        SectionI.ExteriorTest.UnionFind.partIdx ps (2*N)==
          SectionI.ExteriorTest.UnionFind.partIdx ps (SectionH.CountingExterior.ExteriorMesh.portOuter N 0) &&
        SectionI.ExteriorTest.UnionFind.partIdx ps 0!=SectionI.ExteriorTest.UnionFind.partIdx ps (2*N))=true := by
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq]
      exact ⟨⟨⟨hl,h01⟩,h2⟩,h0⟩
    rw [SectionH.CountingExterior.ExteriorMesh.iteT hcond]
    simp only [List.all_map,List.all_eq_true,Function.comp_def]
    intro part hpart
    rw [← Ext.viewMesh_eq]
    exact h part hpart
  refine ⟨?_,hs⟩
  rw [Strong.Exterior.x2Plus_eq] at hs
  exact (Bool.and_eq_true_iff.mp hs).1

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_tree_checked
#print axioms ConvexUnfolding.SectionJ.Canonical.w_mask_checked
#print axioms ConvexUnfolding.SectionJ.Canonical.w_assembly_checks
