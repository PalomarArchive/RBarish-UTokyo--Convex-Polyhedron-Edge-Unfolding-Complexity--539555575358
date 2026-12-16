module

public import ConvexUnfolding.Nets.Canonical.WViewAcceptance
public import ConvexUnfolding.Nets.Canonical.WFiniteViews

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Canonical weak and strong view checks from the finite W developments
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

theorem w_all_view_contacts (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (part : List Nat) (hp : part∈parts x) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hX : Unfolding (canonicalInput x part) X)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x part) (viewPoint x (canonicalA x part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x part).length (DeterministicTreeChecker.parent (canonicalInput x part))
      (DeterministicTreeChecker.left (canonicalInput x part)) (DeterministicTreeChecker.right (canonicalInput x part))
      L (viewHeight x (canonicalA x part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x part).length X L U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (hΓ : Γ<wVScale*(rowMargin (srcT x)/2)) : StrongTreeChecker.StrongContact (canonicalInput x part) X :=
  w_view_contacts_from_tables x src hx o hr
    (wContactTablesA Ext.coeffHeight x src hx o hr) (wContactTablesB Ext.coeffHeight x src hx o hr)
    part hp X L U hX hL hU C Γ hc hC hΓ

theorem w_view_accepts (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (part : List Nat) (hp : part∈parts x) :
    let M := Ext.viewMesh (Labels.mesh x) (srcN x) (Ext.retainedPairs (srcN x) CanB.e0) part
    StrongTarget.check M.1 M.2=true :=
  w_view_accepts_from_tables x src hx o hr
    (wContactTablesA Ext.coeffHeight x src hx o hr) (wContactTablesB Ext.coeffHeight x src hx o hr) part hp

theorem w_canonical_view_checks (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    Ext.x2 (Labels.mesh x) (srcN x) CanB.e0=true ∧ Strong.Exterior.x2Plus (Labels.mesh x) (srcN x) CanB.e0=true := by
  obtain ⟨o,ho,_⟩ := Con.reference_spec Ext.coeffHeight x src hx
  exact w_assembly_checks _ _ _ (parts x) (canonical_comb x src hx) (fun part hp => w_view_accepts x src hx o ho part hp)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_canonical_view_checks
