module
public import ConvexUnfolding.Nets.Assembly.Inverse
public import ConvexUnfolding.Nets.Assembly.ActualUa
public import ConvexUnfolding.Nets.Assembly.ForwardGeometry
public import ConvexUnfolding.Nets.Assembly.Weak
public import ConvexUnfolding.Nets.Assembly.Strong
public import ConvexUnfolding.Nets.Canonical.WCanonicalPositivity
public import ConvexUnfolding.Nets.Tables.ReliefNoZero

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Existence and counting for weak and strong convex edge unfolding

Both counting reductions use the registered polynomial-time query and
factor convention. Their positive-factor and exact count clauses quantify
over every binary input.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly
open Complexity ConvexUnfolding.MachineCounting
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface

theorem weak_reduction : MultiplicativePolyReduction BinarySource.count BinaryTarget.count :=
  weak_reduction_of_open_hypotheses (Canonical.canonical_geometric_x1 height)
    (fun x src hx => (Canonical.w_canonical_view_checks x src hx).1)
    accepted_mask_inverse.1 accepted_mask_inverse.2.1 accepted_mask_inverse.2.2
    (ua_of_no_zero_row SectionK.ReliefPackets.noZero_valid) accepted_forward_geometry.1

theorem strong_reduction : MultiplicativePolyReduction BinarySource.count Strong.StrongTarget.count :=
  strong_reduction_of_open_hypotheses (Canonical.canonical_geometric_x1 height)
    (fun x src hx => (Canonical.w_canonical_view_checks x src hx).2)
    accepted_mask_inverse.1 accepted_mask_inverse.2.1 accepted_mask_inverse.2.2
    (ua_of_no_zero_row SectionK.ReliefPackets.noZero_valid) accepted_forward_geometry.1
    accepted_forward_geometry.2.1 accepted_forward_geometry.2.2

theorem weak_classification :
    NPComplete BinaryTarget.language ∧ InSharpP BinaryTarget.count ∧
      ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f BinaryTarget.count := by
  refine ⟨(SectionG.TargetClassificationFromReduction.target_classification weak_reduction).1,
    SectionG.TargetClassificationFromReduction.target_membership.2,?_⟩
  intro f hf
  exact MultiplicativePolyReduction.precompose_parsimonious
    (CNSVerifier.Full.cns_sharpPComplete.2 f hf) weak_reduction

theorem strong_classification :
    NPComplete Strong.StrongTarget.language ∧ InSharpP Strong.StrongTarget.count ∧
      ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f Strong.StrongTarget.count := by
  refine ⟨(Strong.StrongVerifier.strong_target_classification strong_reduction).1,
    Strong.StrongVerifier.strong_inSharpP,?_⟩
  intro f hf
  exact MultiplicativePolyReduction.precompose_parsimonious
    (CNSVerifier.Full.cns_sharpPComplete.2 f hf) strong_reduction

#print axioms weak_reduction
#print axioms strong_reduction
#print axioms weak_classification
#print axioms strong_classification
end ConvexUnfolding.SectionJ.Assembly
