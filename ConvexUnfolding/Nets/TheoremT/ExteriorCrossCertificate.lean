module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalPoint
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalEdge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Accepted exterior pairs have a paid separator in the actual developed tree
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionK.ExteriorX1

noncomputable section

open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.Restrict ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionC.DyadicBounds

theorem oriented_exterior_certificate (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hx1 : Ext.x1 coeffHeight x e=true) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (ha : inBOf (srcN x) e f=false) (hb : inBOf (srcN x) e g=true) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
    CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
  obtain ⟨o,q,U,href,_,_,_,_⟩ := hD.2
  have hx1' : x1Of (refP o) (refH o) nuC circumC (srcN x) e=true := by exact (reference_x1_value x e o href).symm.trans hx1
  have hacc := accepted_pair _ _ _ _ _ (Val.srcN_pos x src hfwd.1) e (actual_footprint coeffHeight x src hfwd.1 o href)
    hfwd.2.1 hx1' f g hf hg ha hb
  cases hcl : classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g) with
  | disjoint => exact forward_disjoint_certificate x src e σ β hfwd X Lay V C Γ hD o href f g hf hg hcl
  | point R => exact forward_point_certificate x src e σ β hfwd X Lay V C Γ hD hx1 o href f g hf hg ha hb R hcl
  | edge R => exact Or.inl (forward_edge_certificate x src e σ β hfwd X Lay V C Γ hD hx1 o href f g hf hg ha hb R hcl)
  | overlap => exact False.elim (Bool.false_ne_true (show acceptFirstOrder .overlap _=true from hcl ▸ hacc))
  | unexpected => exact False.elim (Bool.false_ne_true (show acceptFirstOrder .unexpected _=true from hcl ▸ hacc))

theorem forward_exterior_certificate (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hx1 : Ext.x1 coeffHeight x e=true) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (hab : inBOf (srcN x) e f≠inBOf (srcN x) e g) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
    CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
  cases ha : inBOf (srcN x) e f <;> cases hb : inBOf (srcN x) e g
  · exact False.elim (hab (ha.trans hb.symm))
  · exact oriented_exterior_certificate x src e σ β hfwd X Lay V C Γ hD hx1 f g hf hg ha hb
  · exact (oriented_exterior_certificate x src e σ β hfwd X Lay V C Γ hD hx1 g f hg hf hb ha).symm
  · exact False.elim (hab (ha.trans hb.symm))

#print axioms forward_exterior_certificate
end
end ConvexUnfolding.SectionK.ExteriorSAT
