module

public import ConvexUnfolding.Nets.Obstruction.DevelopmentSeparation
public import ConvexUnfolding.Nets.Obstruction.FanGlue
public import ConvexUnfolding.Nets.Assembly.Strong
public import ConvexUnfolding.Nets.Fibers.ForwardUb

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One pair inventory for weak forward acceptance and strong unglued contact

Keep the same-assembly label on the direct weak case for exteriors that also pass the strong test.
Its other alternatives are the unchanged two directed row certificates and
the actual checker-record fan. For an unglued pair outside one assembly,
only the row alternatives can apply. This statement leaves the numerical
row coverage and the weak convex fan statement explicit.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SharedCoverage

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib

/-- Pair coverage for all weakly accepted exteriors. At a strongly accepted
exterior, the direct interior case must come from an actual assembly. -/
def ForwardPairRows : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    ∀ (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat),
      let m := Labels.mesh x
      let mask := FwdC.fwd m x e σ β
      Fib.TDataRef x mask X Lay V C Γ →
      ∀ i j, i<CT.trF m mask → j<CT.trF m mask → i≠j →
        ((Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) ∨
            extAccOf Assembly.strongExterior x e=false) ∧
          InteriorsDisjoint (X i) (X j)) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
        FwdB2.FanT m mask i j

theorem weak_rows (h : ForwardPairRows) :
    Fib.PairRowsRef Assembly.weakExterior TheoremT.sideGap TheoremT.rowGap := by
  intro x src e σ β hf he X Lay V C Γ hD i j hi hj hij
  rcases h x src e σ β hf he X Lay V C Γ hD i j hi hj hij with hd | hrest
  · exact Or.inl hd.2
  · exact Or.inr hrest

/-- Outside a single assembly, a pair in the concrete construction must have
a certificate or an actual traversal fan whenever the shared row inventory holds. -/
theorem separated_pair_rows (hRows : ForwardPairRows) (x : W) (src : BinarySource.Source)
    (e σ β : W) (hfwd : Fib.DecodedForward x src e σ β)
    (hew : extAccOf Assembly.weakExterior x e=true) (hes : extAccOf Assembly.strongExterior x e=true)
    (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat)
    (hD : Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (f g : Nat) (hf : f<(Labels.mesh x).faces.length) (hg : g<(Labels.mesh x).faces.length)
    (hfg : f≠g) (hsep : ¬Strong.PairClasses.SameAsm (srcN x) e f g) :
    let m := Labels.mesh x
    let mask := FwdC.fwd m x e σ β
    let r := traversal m mask
    let i := sourceToOrder r f
    let j := sourceToOrder r g
    (FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
     FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (TheoremT.sideGap x) (TheoremT.rowGap x)) ∨
     (i<CT.trF m mask ∧ j<CT.trF m mask ∧ FwdB2.mfOf m mask i=f ∧ FwdB2.mfOf m mask j=g ∧
       FwdB2.FanT m mask i j) := by
  let m := Labels.mesh x
  let mask := FwdC.fwd m x e σ β
  let r := traversal m mask
  let i := sourceToOrder r f
  let j := sourceToOrder r g
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hfwd
  have hr : RouteValid m mask r := Labels.forward_route x src hx e σ β hd hσ hT hβ
  have hfi := hr.2.2.2.2.2.2.2.1 f hf
  have hgi := hr.2.2.2.2.2.2.2.1 g hg
  have hi : i<CT.trF m mask := by simpa [i,r,CT.trF,CT.trIn] using hfi.1
  have hj : j<CT.trF m mask := by simpa [j,r,CT.trF,CT.trIn] using hgi.1
  have hs : FwdB2.mfOf m mask i=f := hfi.2
  have ht : FwdB2.mfOf m mask j=g := hgi.2
  have hij : i≠j := fun h => hfg (hs.symm.trans ((congrArg (FwdB2.mfOf m mask) h).trans ht))
  rcases hRows x src e σ β ⟨hx,hd,hσ,hT,hβ⟩ hew X Lay V C Γ hD i j hi hj hij with h|h|h|h
  · rcases h.1 with ha|he
    · change Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) at ha
      rw [hs,ht] at ha
      exact False.elim (hsep ha)
    · rw [hes] at he
      cases he
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨hi,hj,hs,ht,h⟩

theorem strong_unglued_of_rows (hRows : ForwardPairRows) :
    Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior := by
  intro x src hx e σ β he hσ hT hβ q hglue hdev hdis f g hf hg hfg hsep hu
  have hew : extAccOf Assembly.weakExterior x e=true :=
    Strong.Exterior.extAccOf_strong_weak Assembly.x1Program Ext.asmW Assembly.bodyProgram Ext.asmW_spec x e he
  have hd := Assembly.weakExterior_decodes x src hx e hew
  have hfwd : Fib.DecodedForward x src e σ β := ⟨hx,hd,hσ,hT,hβ⟩
  let m := Labels.mesh x
  let mask := FwdC.fwd m x e σ β
  let r := traversal m mask
  have hr : RouteValid m mask r := Labels.forward_route x src hx e σ β hd hσ hT hβ
  obtain ⟨X,Lay,V,C,Γ,hD,hC,hΓ⟩ := TheoremT.fwd_reference_spec x src e σ β hfwd
  rcases separated_pair_rows hRows x src e σ β hfwd hew he X Lay V C Γ hD f g hf hg hfg hsep with
    hcert|⟨hi,hj,hs,ht,hfan⟩
  · exact StrictRows.reference_pair_in_mesh x mask src hx hr X Lay V C Γ _ _ hD hC hΓ
      f g hf hg q hglue hdev hdis hcert _
  · have huf : Strong.PairClasses.Unglued m mask (FwdB2.mfOf m mask (sourceToOrder r f))
        (FwdB2.mfOf m mask (sourceToOrder r g)) := by
      rw [hs,ht]
      exact hu
    exact False.elim (FanGlue.unglued_not_fan m mask (Labels.mesh_valid x src hx)
      (Strong.BodyFacets.body_noTwin Ext.coeffHeight Labels.body_valid x src hx)
      (Strong.BodyCorners.body_cornersDistinct Ext.coeffHeight Labels.body_valid x src hx) hr _ _ hi hj huf hfan)

/-- The concrete U(b) and universal strong unglued premises from a single pair
coverage proof and the weak convex-fan disjointness statement. -/
theorem weak_forward_and_strong_unglued (hRows : ForwardPairRows)
    (hFan : FwdB2.FanDisjSpec2 Labels.mesh) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior ∧
      Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior :=
  ⟨Fib.ubForward_concrete (weak_rows hRows) hFan, strong_unglued_of_rows hRows⟩

end ConvexUnfolding.SectionJ.SharedCoverage

#print axioms ConvexUnfolding.SectionJ.SharedCoverage.weak_forward_and_strong_unglued
