module
public import ConvexUnfolding.Nets.Obstruction.FanCoverage
public import ConvexUnfolding.Nets.TheoremT.BoundPhysical

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forward coverage with a physical closed-face comparison

For a pair outside one assembly with no glued corner, one may also prove
directly that its interiors are disjoint, and that its closures are disjoint
when the strong exterior passes. This permits transferring an X2 barrier
across a retained boundary hinge.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.SharedCoverage
noncomputable section

def PaidPair (x e : W) (m : Mesh) (M : W) (X Lay : Fib.RLayout) (V : Fib.RField) (i j : Nat) : Prop :=
  (InteriorsDisjoint (X i) (X j) ∧ (extAccOf Assembly.strongExterior x e=true →
    ∀ p, Closed (X i) p → Closed (X j) p → False)) ∨
  FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
  FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (TheoremT.sideGap x) (TheoremT.rowGap x) ∨ FwdB2.FanT m M i j

def PhysicalCrossPairs : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    ∀ (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat),
      let m := Labels.mesh x
      let M := FwdC.fwd m x e σ β
      Fib.TDataRef x M X Lay V C Γ → BodyBound x M X Lay V C Γ → C<TheoremT.sideGap x → Γ<TheoremT.rowGap x →
      ∀ i j, i<CT.trF m M → j<CT.trF m M → i≠j →
        ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) →
        Strong.PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) →
        PaidPair x e m M X Lay V i j

theorem weak_from_physical (rows : PhysicalCrossPairs) (fans : ForwardWeakFans) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior := by
  intro x src hx e σ β he hσ hT hβ
  have hd := Assembly.weakExterior_decodes x src hx e he
  have hfwd : Fib.DecodedForward x src e σ β := ⟨hx,hd,hσ,hT,hβ⟩
  let m := Labels.mesh x
  let M := FwdC.fwd m x e σ β
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  obtain ⟨X,Lay,V,C,Γ,hD,hBound,hC,hΓ⟩ := forward_physical x src e σ β hfwd
  obtain ⟨X0,hu,hI,hTF,hccw,hAU,_⟩ := hD.to_data
  apply FwdB2.check_of_tree Ext.coeffHeight Labels.body_valid x src hx e σ β hd hσ hT hβ X0 hu
  intro i j hi hj hij
  have back (h : InteriorsDisjoint (X i) (X j)) : InteriorsDisjoint (X0 i) (X0 j) :=
    fun p ⟨a,b⟩ => h p ⟨(hI i hi p).mpr a,(hI j hj p).mpr b⟩
  by_cases same : Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m M i) (FwdB2.mfOf m M j)
  · exact back (AssemblyView.same_assembly_disjoint x src e σ β hfwd he X Lay V C Γ hD i j hi hj hij same)
  rcases FanGlue.unglued_or_fan m M (Labels.mesh_valid x src hx) hr i j hi hj with u|f
  · rcases rows x src e σ β hfwd he X Lay V C Γ hD hBound hC hΓ i j hi hj hij same u with h|h|h|h
    · exact back h.1
    · exact back (FwdB.certAny_disjoint _ X Lay V _ C Γ hTF hAU hccw i j hi hj _ _ hC hΓ h)
    · exact back (FwdB.disj_symm _ _ (FwdB.certAny_disjoint _ X Lay V _ C Γ hTF hAU hccw j i hj hi _ _ hC hΓ h))
    · exact fans x src e σ β hfwd he X0 hu i j hi hj hij h
  · exact fans x src e σ β hfwd he X0 hu i j hi hj hij f

theorem unglued_from_physical (rows : PhysicalCrossPairs) :
    Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior := by
  intro x src hx e σ β he hσ hT hβ q hglue hdev hdis f g hf hg hfg hsep hu
  have hew : extAccOf Assembly.weakExterior x e=true :=
    Strong.Exterior.extAccOf_strong_weak Assembly.x1Program Ext.asmW Assembly.bodyProgram Ext.asmW_spec x e he
  have hd := Assembly.weakExterior_decodes x src hx e hew
  have hfwd : Fib.DecodedForward x src e σ β := ⟨hx,hd,hσ,hT,hβ⟩
  let m := Labels.mesh x
  let M := FwdC.fwd m x e σ β
  let r := traversal m M
  let i := sourceToOrder r f
  let j := sourceToOrder r g
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  obtain ⟨X,Lay,V,C,Γ,hD,hBound,hC,hΓ⟩ := forward_physical x src e σ β hfwd
  obtain ⟨hi',hs⟩ := hr.2.2.2.2.2.2.2.1 f hf
  obtain ⟨hj',ht⟩ := hr.2.2.2.2.2.2.2.1 g hg
  change FwdB2.mfOf m M i=f at hs
  change FwdB2.mfOf m M j=g at ht
  have hi : i<CT.trF m M := by simpa only [CT.trF,CT.trIn,records_length] using hi'
  have hj : j<CT.trF m M := by simpa only [CT.trF,CT.trIn,records_length] using hj'
  have hij : i≠j := fun eq => hfg (hs.symm.trans ((congrArg (FwdB2.mfOf m M) eq).trans ht))
  have u : Strong.PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) := by rw [hs,ht]; exact hu
  have h := rows x src e σ β hfwd hew X Lay V C Γ hD hBound hC hΓ i j hi hj hij (by rw [hs,ht]; exact hsep) u
  rcases h with direct|h|h|h
  · obtain ⟨X0,hX,hI,_,hccw,_,_⟩ := hD.to_data
    have closed := StrictRows.record_pair_in_mesh m M (Labels.mesh_valid x src hx) hr f g hf hg q hglue hdev hdis X0 hX (by
      intro p hp hq
      exact direct.2 he p (StrictRows.closed_of_interior_inclusion _ _ (hccw i hi).1 (fun z => (hI i hi z).mpr) p hp)
        (StrictRows.closed_of_interior_inclusion _ _ (hccw j hj).1 (fun z => (hI j hj z).mpr) p hq))
    exact fun p hp hq => False.elim (closed p hp hq)
  · exact StrictRows.reference_pair_in_mesh x M src hx hr X Lay V C Γ _ _ hD hC hΓ
      f g hf hg q hglue hdev hdis (Or.inl h) _
  · exact StrictRows.reference_pair_in_mesh x M src hx hr X Lay V C Γ _ _ hD hC hΓ
      f g hf hg q hglue hdev hdis (Or.inr h) _
  · exact False.elim (FanGlue.unglued_not_fan m M (Labels.mesh_valid x src hx)
      (Strong.BodyFacets.body_noTwin Ext.coeffHeight Labels.body_valid x src hx)
      (Strong.BodyCorners.body_cornersDistinct Ext.coeffHeight Labels.body_valid x src hx) hr _ _ hi hj u h)

#print axioms weak_from_physical
#print axioms unglued_from_physical
end
end ConvexUnfolding.SectionK.FacePairs
