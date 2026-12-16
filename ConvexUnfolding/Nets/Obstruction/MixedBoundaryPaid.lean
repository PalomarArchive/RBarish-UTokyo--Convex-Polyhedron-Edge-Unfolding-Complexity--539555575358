module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryProtected
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryBaselines
public import ConvexUnfolding.Nets.TheoremT.MixedSharedBoundaryLabels
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairCoverage

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Payment and residual rows at the fixed source boundary

The finite distance table, the actual glued hinges and the decoded assembly
bits reduce fixed boundary pairs to the active left and right root fans and
the two bottom-port pairs.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.FacePairs
noncomputable section

/-- Upper and lower active-root support rows that survive the boundary hinges
and the compulsory connections of the baseline disks. -/
def ActiveBoundary (k g : Nat) : Prop :=
  (k=0 ∧ (g<8 ∨ g=140)) ∨ (k=1 ∧ (g=140 ∨ (144≤g ∧ g≤151))) ∨
    (k=4 ∧ (g=137 ∨ g=143 ∨ g=281 ∨ g=286))

theorem fixed_boundary_payment (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.weakExterior x e=true)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ) (hC : C<sideGap x) (hΓ : Γ<rowGap x)
    (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<1797) (shared : ¬NoCommonRoot (srcN x) (boundaryFace (srcN x) k) g) :
    let m := Labels.mesh x
    let M := FwdC.fwd m x e σ β
    let i := Labels.faceInTree x M (boundaryFace (srcN x) k)
    let j := exteriorTreeFace x M g
    ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) →
      PaidPair x e m M X Lay V i j ∨ ActiveBoundary k g := by
  intro m M i j separated
  let N := srcN x
  have hn := Val.srcN_pos x src hfwd.1
  have upper := shared_root_upper N _ g hg shared
  have root := fixed_shared_root N k g hn hk shared
  have alternatives := fixed_boundary_coverage k g hk upper root
  by_cases h : hasBoundary k g 0=true ∨ (k<2 ∧ hasBoundary k g (2-k)=true ∧ hasBoundary (1-k) g 0=true)
  · have hx1 := ((FwdA.acc_iff Assembly.weakExterior (Ext.x1 Ext.coeffHeight) Assembly.bodyProgram Labels.mesh
        (fun x src hx e => Registered.weakExteriorQ_meaning_final x src e hx) Assembly.body_parse x src hfwd.1 e).mp he).2.1
    have dis := protected_boundary x src e σ β hfwd X Lay V C Γ hD hBody hC hΓ hx1 k g hk upper h separated
    exact Or.inl (Or.inl ⟨fun p ⟨a,b⟩ => dis p (interior_closed _ _ a) (interior_closed _ _ b),fun _ => dis⟩)
  · right
    have res : boundaryResidual k g=true := by
      rcases alternatives with a|a|a
      · exact False.elim (h (Or.inl a))
      · exact False.elim (h (Or.inr a))
      · exact a
    have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
    have flag := boundary_flag x src hfwd.1 M route e hfwd.2.1 k g hk hg separated
    obtain ⟨b139,b141,b285,b286⟩ := fixed_baseline_flags N hn e hfwd.2.1
    rcases hk with rfl|rfl|rfl
    · left; refine ⟨rfl,?_⟩
      have bad : g≠139 := by rintro rfl; exact flag b139.symm
      simp [boundaryResidual] at res
      omega
    · right; left; refine ⟨rfl,?_⟩
      have bad1 : g≠141 := by rintro rfl; exact flag b141.symm
      have bad2 : g≠285 := by rintro rfl; exact flag b285.symm
      have bad3 : g≠286 := by rintro rfl; exact flag b286.symm
      simp [boundaryResidual] at res
      omega
    · right; right; refine ⟨rfl,?_⟩
      simpa [boundaryResidual,List.contains_iff_mem] using res

#print axioms fixed_boundary_payment
end
end ConvexUnfolding.SectionK.MixedFaces
