module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryProtected
public import ConvexUnfolding.Nets.Obstruction.SameAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A bottom-cap separator for the active root support rows

X2 covers pairs inside a single assembly. For pairs in different assemblies
the compulsory bottom port and the strict corner crossing protect the cap.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
noncomputable section

def bottomGuardFaces : List Nat := [0,1,2,3,4,5,6,7,139,140,141,144,145,146,147,148,149,150,151]

private theorem bottom_guard_checked : bottomGuardFaces.all (fun g => decide (g<561) && hasBoundary 4 g 0)=true := by decide +kernel

theorem bottom_support_disjoint (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.weakExterior x e=true)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (g : Nat) (hg : g∈bottomGuardFaces) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    InteriorsDisjoint (X (Labels.faceInTree x M (2*srcN x))) (X (exteriorTreeFace x M g)) := by
  intro m M
  let N := srcN x
  let i := Labels.faceInTree x M (2*N)
  let j := exteriorTreeFace x M g
  obtain ⟨lt,plan⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bottom_guard_checked g hg)
  have upper : g<561 := of_decide_eq_true lt
  by_cases same : Strong.PairClasses.SameAsm N e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j)
  · have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
    have hf : 2*N<nFaces N := by unfold nFaces; omega
    have hq : g+(2*N+1)<nFaces N := by unfold nFaces; omega
    have neq : i≠j := fun hh => (show 2*N≠g+(2*N+1) by omega)
      (full_face_tree_injective x src hfwd.1 M route _ _ hf hq hh)
    exact AssemblyView.same_assembly_disjoint x src e σ β hfwd he X Lay V C Γ hD i j
      (full_face_tree_lt x src hfwd.1 M route _ hf) (full_face_tree_lt x src hfwd.1 M route _ hq) neq same
  · have hx1 := ((FwdA.acc_iff Assembly.weakExterior (Ext.x1 Ext.coeffHeight) Assembly.bodyProgram Labels.mesh
        (fun x src hx e => Registered.weakExteriorQ_meaning_final x src e hx) Assembly.body_parse x src hfwd.1 e).mp he).2.1
    have dis := protected_boundary x src e σ β hfwd X Lay V C Γ hD hBody hC hΓ hx1 4 g (by omega) upper
      (Or.inl plan) same
    exact fun p ⟨a,b⟩ => dis p (interior_closed _ _ a) (interior_closed _ _ b)

#print axioms bottom_support_disjoint
end
end ConvexUnfolding.SectionK.MixedFaces
