module

public import ConvexUnfolding.Nets.Fibers.ForwardUa

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forward acceptance from reference-bound pair coverage

S6 supplies the actual reference witness and strict analytic reserves. This
consumer keeps that provenance when asking for pair certificates. The pair
coverage and convex-fan nonoverlap statements are explicit geometric
hypotheses of this module. No unrestricted inherited row specification is inferred.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Fib

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionH.Reduction.Geometry

/-- The finite geometric cases must cover every distinct pair in the same S6 witness. -/
def PairRowsRef (extW : W → W) (ds dr : W → Rat) : Prop :=
  ∀ x src e σ β, DecodedForward x src e σ β → extAccOf extW x e = true →
    ∀ (X Lay : RLayout) (V : RField) (C Γ : Rat),
      TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ →
      ∀ i j, i < CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) →
        j < CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) → i ≠ j →
        InteriorsDisjoint (X i) (X j) ∨
          FwdB.CertAny Lay V (AdmW 4) i j (ds x) (dr x) ∨
          FwdB.CertAny Lay V (AdmW 4) j i (ds x) (dr x) ∨
          FwdB2.FanT (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) i j

theorem pairwise_ref_of_rows (extW : W → W) (ds dr : W → Rat)
    (hRows : PairRowsRef extW ds dr) (hFan : FwdB2.FanDisjSpec2 Labels.mesh)
    (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : DecodedForward x src e σ β) (he : extAccOf extW x e = true)
    (X Lay : RLayout) (V : RField) (C Γ : Rat)
    (hD : TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C < ds x) (hΓ : Γ < dr x) :
    ∃ X0 : RLayout,
      Unfolding (CT.trIn (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β)) X0 ∧
      PairwiseDisjoint (CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β)) X0 := by
  obtain ⟨X0, hu, hI, hT, hccw, hAU, _⟩ := hD.to_data
  refine ⟨X0, hu, ?_⟩
  intro i j hi hj hij
  have back : InteriorsDisjoint (X i) (X j) → InteriorsDisjoint (X0 i) (X0 j) :=
    fun h p ⟨ha, hb⟩ => h p ⟨(hI i hi p).mpr ha, (hI j hj p).mpr hb⟩
  rcases hRows x src e σ β hf he X Lay V C Γ hD i j hi hj hij with h | h | h | h
  · exact back h
  · exact back (FwdB.certAny_disjoint _ X Lay V (AdmW 4) C Γ hT hAU hccw
      i j hi hj (ds x) (dr x) hC hΓ h)
  · exact back (FwdB.disj_symm _ _ (FwdB.certAny_disjoint _ X Lay V (AdmW 4) C Γ
      hT hAU hccw j i hj hi (ds x) (dr x) hC hΓ h))
  · exact hFan x src hf.1 _ X0 hu i j hi hj hij h

/-- Concrete U(b) reducer with S6 and the unconditional registered meaning supplied. -/
theorem ubForward_concrete
    (hRows : PairRowsRef Assembly.weakExterior TheoremT.sideGap TheoremT.rowGap)
    (hFan : FwdB2.FanDisjSpec2 Labels.mesh) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior := by
  intro x src hp e σ β he hσl hσT hβ
  have hd := Assembly.weakExterior_decodes x src hp e he
  have hf : DecodedForward x src e σ β := ⟨hp, hd, hσl, hσT, hβ⟩
  obtain ⟨X, Lay, V, C, Γ, hD, hC, hΓ⟩ := TheoremT.fwd_reference_spec x src e σ β hf
  obtain ⟨X0, hu, hdis⟩ := pairwise_ref_of_rows Assembly.weakExterior
    TheoremT.sideGap TheoremT.rowGap hRows hFan x src e σ β hf he X Lay V C Γ hD hC hΓ
  exact FwdB2.check_of_tree Ext.coeffHeight Labels.body_valid x src hp e σ β hd hσl hσT hβ
    X0 hu hdis

end ConvexUnfolding.SectionJ.Fib

#print axioms ConvexUnfolding.SectionJ.Fib.pairwise_ref_of_rows
#print axioms ConvexUnfolding.SectionJ.Fib.ubForward_concrete
