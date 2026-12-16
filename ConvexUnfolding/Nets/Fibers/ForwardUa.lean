module

public import ConvexUnfolding.Nets.Fibers.ReferenceData
public import ConvexUnfolding.Nets.TheoremT.S6
public import ConvexUnfolding.Nets.Assembly.Common
public import ConvexUnfolding.Nets.Unfoldings.Class1Forward

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forward rejection with actual reference provenance

This additive interface restricts the row obligation to the actual reference
geometry and field supplied by S6. The inherited unrestricted TData2 row
specifications are unchanged. The separating row and class-1 geometry remain
explicit hypotheses; this module proves their consumer, not those hypotheses.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Fib

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionH.Reduction.Geometry

/-- Lemma 7.2 rejection rows, only for data bound to the actual reference. -/
def Lemma72RejRef (x1 : W → W → Bool) (ds dr : W → Rat) : Prop :=
  ∀ x src e σ β, DecodedForward x src e σ β →
    ∀ (X Lay : RLayout) (V : RField) (C Γ : Rat),
      TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ →
      x1 x e = false →
      ∃ i j, i < CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) ∧
        j < CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) ∧
        i ≠ j ∧ FwdK.Rejection Lay V i j (ds x) (dr x)

theorem x1_of_accepted_ref (x1 : W → W → Bool) (ds dr : W → Rat)
    (hT : FwdRefSpec ds dr) (h72 : Lemma72RejRef x1 ds dr)
    (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : DecodedForward x src e σ β)
    (hc : MaskAdapter.check (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) = true) :
    x1 x e = true := by
  cases h1 : x1 x e with
  | true => rfl
  | false =>
    obtain ⟨X, Lay, V, C, Γ, hD, hC, hΓ⟩ := hT x src e σ β hf
    obtain ⟨i, j, hi, hj, hij, hrej⟩ := h72 x src e σ β hf X Lay V C Γ hD h1
    have hd := hD.to_data
    obtain ⟨_, _, _, hTF, hccw, hAU, hAP⟩ := id hd
    have hov := FwdK.rej_overlap _ X Lay V (AdmW 4) C Γ hTF i j hi hj hij
      hAU hAP (ds x) (dr x) hC hΓ (hccw i hi).1 (hccw j hj).1 FwdT.triSAT hrej
    have hn := FwdB2.check_false_of_tData2 _ _ X Lay V (AdmW 4) C Γ hd hov
    rw [hc] at hn
    exact absurd hn (by simp)

/-- U(a)'s implication consumes reference-bound rows without strengthening S6. -/
theorem uaForward_ref_of_lemmas (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (ds dr : W → Rat) (hE : FwdA.ExtMeaning extW x1 bodyW)
    (hP : FwdA.ParseSpec bodyW Labels.mesh) (hX2 : FwdA.Class1FwdSpec Labels.mesh)
    (hT : FwdRefSpec ds dr) (h72 : Lemma72RejRef x1 ds dr) :
    SectionI.Fib.UaForwardSpec Labels.mesh extW := by
  intro x src hp e σ β hd hσl hσT hβ hc
  rw [FwdA.acc_iff extW x1 bodyW Labels.mesh hE hP x src hp e]
  exact ⟨hd, x1_of_accepted_ref x1 ds dr hT h72 x src e σ β
    ⟨hp, hd, hσl, hσT, hβ⟩ hc,
    hX2 x src hp e σ β hd hσl hσT hβ hc⟩

/-- Concrete U(a) reducer: S6, class-1 acceptance, and all program/budget
bridges are supplied. Only the actual-reference rejection rows remain. -/
theorem uaForward_concrete
    (h72 : Lemma72RejRef (Ext.x1 Ext.coeffHeight) TheoremT.sideGap TheoremT.rowGap) :
    SectionI.Fib.UaForwardSpec Assembly.mesh Assembly.weakExterior := by
  have hE : FwdA.ExtMeaning Assembly.weakExterior (Ext.x1 Ext.coeffHeight)
      Assembly.bodyProgram := fun x src hx e =>
    Registered.weakExteriorQ_meaning_final x src e hx
  have hP : FwdA.ParseSpec Assembly.bodyProgram Labels.mesh :=
    Assembly.body_parse
  exact uaForward_ref_of_lemmas Assembly.weakExterior (Ext.x1 Ext.coeffHeight)
    Assembly.bodyProgram TheoremT.sideGap TheoremT.rowGap hE hP Development.class1_forward
    TheoremT.fwd_reference_spec h72

end ConvexUnfolding.SectionJ.Fib

#print axioms ConvexUnfolding.SectionJ.Fib.x1_of_accepted_ref
#print axioms ConvexUnfolding.SectionJ.Fib.uaForward_ref_of_lemmas
#print axioms ConvexUnfolding.SectionJ.Fib.uaForward_concrete
