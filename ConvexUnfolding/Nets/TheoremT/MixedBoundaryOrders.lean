module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryHinges
public import ConvexUnfolding.Nets.TheoremT.SourceRawFrame
public import ConvexUnfolding.Nets.TheoremT.BoundPhysical

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One ordering for boundary hinge endpoints and physical crossing tests
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.SourcePairs

def BoundaryGlued (N : Nat) (A : Nat → Fin 3 → Point Rat) : Prop :=
  (∀ c, c<3 →
    A (portFace N c) 0=A (bridgeFace c+(2*N+1)) 0 ∧ A (portFace N c) 1=A (bridgeFace c+(2*N+1)) 2) ∧
  A 0 0=A 1 1 ∧ A 0 2=A 1 2

private theorem body_order_corner (Bod q : Nat → Triangle Rat) (i : Nat) (k : Fin 3) :
    corner (CP.pX (FwdB2.sgnP q) Bod i) ((signedOrder q i).index k)=corner (Bod i) k := by
  unfold CP.pX FwdB2.sgnP signedOrder
  split <;> rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem physical_boundary_orders (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ : Rat) :
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    let N := srcN x
    FacePairs.BodyBound x M X Lay V C Γ →
    ∃ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order),
      Con.reference coeffHeight x=some o ∧ Nondegenerate s ∧ RootGram s t ∧
      (∀ f, f<nFaces N → ∀ k : Fin 3, corner (Lay (fi f)) ((ord f).index k)=
        normalize s t (corner (referenceFace (refP o) N e f) k)) ∧
      BoundaryGlued N (fun f k => corner (X (fi f)) ((ord f).index k)) := by
  intro M fi N hBody
  obtain ⟨o,Bod,q,U,href,hBod,hq,_,_,hX,hL,_⟩ := hBody
  obtain ⟨s,t,S,E,hS,hE,hs,hg,frame⟩ := full_forward_raw_frame x src e σ β hfwd o href q hq
  let raw := rawOrder N S E
  let ord := fun f => Labels.composeOrder (signedOrder q (fi f)) (raw f)
  have ordered (Q : Nat → Triangle Rat) (f : Nat) (k : Fin 3) :
      corner (CP.pX (FwdB2.sgnP q) Q (fi f)) ((ord f).index k)=corner (Q (fi f)) ((raw f).index k) := by
    rw [show (ord f).index k=(signedOrder q (fi f)).index ((raw f).index k) from Labels.composeOrder_index ..]
    exact body_order_corner Q q _ _
  refine ⟨o,s,t,ord,href,hs,hg,?_,?_⟩
  · intro f hf k
    rw [hL,ordered]
    exact frame f hf k
  · constructor
    · intro c hc
      have kp := body_port_endpoints x src e σ β hfwd Bod S E hBod hS hE c hc
      have hcap : portFace N c≤2*N := (source_port_labels N (Val.srcN_pos x src hfwd.1) c hc).1
      have hh : ¬bridgeFace c+(2*N+1)≤2*N := by omega
      have hsub : bridgeFace c+(2*N+1)-(2*N+1)=bridgeFace c := by omega
      simp only [hX,ordered,raw,rawOrder,hcap,hh,ite_true,ite_false,hsub]
      exact kp
    · have hp : 0<N := Val.srcN_pos x src hfwd.1
      have h0 : 0≤2*N := Nat.zero_le _
      have h1 : 1≤2*N := by omega
      simp only [hX,ordered,raw,rawOrder,h0,h1,ite_true]
      exact body_seam_endpoints x src e σ β hfwd Bod S hBod hS

#print axioms physical_boundary_orders
end ConvexUnfolding.SectionK.MixedFaces
