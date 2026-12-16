module

public import ConvexUnfolding.Nets.Obstruction.SameAssembly
public import ConvexUnfolding.Nets.Obstruction.CandidateRays
public import ConvexUnfolding.Nets.Obstruction.MarkedFan
public import ConvexUnfolding.Nets.Obstruction.ShortRecordFan

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The vertex case for every admitted exterior and every physical development

Only the remaining longer fan branch of the shared pair classification needs the
four candidate-ray comparisons. The basis, permutations and union-find
marks come from the particular mask under the original quantifiers.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SharedCoverage

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib

/-- Four outgoing-ray comparisons for the fan branch of a separated
vertex-glued pair, in the deterministic candidate of that same exterior. -/
def ForwardFanRays : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.strongExterior x e=true →
    let m := Labels.mesh x
    let mask := FwdC.fwd m x e σ β
    let r := traversal m mask
    let S := VertexRays.meshCandidate m mask
    ∀ f g, f<m.faces.length → g<m.faces.length → f≠g → ¬Strong.PairClasses.SameAsm (srcN x) e f g →
      ¬ShortRecordFan.TwoHinge m mask f g →
      Strong.PairClasses.VertexGlued m mask f g → FwdB2.FanT m mask (sourceToOrder r f) (sourceToOrder r g) →
      ∀ i j : Fin 3, Strong.MeshGlue.MeshIdentified m mask (f,i.val) (g,j.val) →
      ∀ u v : Fin 3, u≠i → v≠j →
        VertexRays.RaysApart (corner (S f) i) (corner (S f) u) (corner (S g) v)

theorem strong_vertex_of_fan_rays (hRays : ForwardFanRays) :
    Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior := by
  intro x src hx e σ β he hσ hT hβ q hglue hdev hdis f g hf hg hfg hsep hv
  have hew : extAccOf Assembly.weakExterior x e=true :=
    Strong.Exterior.extAccOf_strong_weak Assembly.x1Program Ext.asmW Assembly.bodyProgram Ext.asmW_spec x e he
  have hd := Assembly.weakExterior_decodes x src hx e hew
  have hfwd : Fib.DecodedForward x src e σ β := ⟨hx,hd,hσ,hT,hβ⟩
  let m := Labels.mesh x
  let mask := FwdC.fwd m x e σ β
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  by_cases hshort : ShortRecordFan.TwoHinge m mask f g
  · exact ShortRecordFan.physical_contacts (Labels.data x) m (Labels.mesh_from_data x src hx) mask q
      hglue hdev hdis f g hf hg hfg hshort
  obtain ⟨k,hk,_⟩ := hv.2
  have hfan := FanGlue.fan_of_marked_corner m mask (Labels.mesh_valid x src hx) hr f g hf hg k hk
  exact VertexRays.vertex_of_candidate_rays m mask (Labels.mesh_valid x src hx) hr q hglue hdev hdis
    f g hf hg hfg hv (hRays x src e σ β hfwd he f g hf hg hfg hsep hshort hv hfan)

/-- After the marked-fan and same-assembly theorems, row comparisons are
needed only for actual unglued pairs in separate assemblies. -/
def UngluedPairRows : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    ∀ (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat),
      let m := Labels.mesh x
      let mask := FwdC.fwd m x e σ β
      Fib.TDataRef x mask X Lay V C Γ →
      ∀ i j, i<CT.trF m mask → j<CT.trF m mask → i≠j →
        ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) →
        Strong.PairClasses.Unglued m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) →
        (extAccOf Assembly.strongExterior x e=false ∧ InteriorsDisjoint (X i) (X j)) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (TheoremT.sideGap x) (TheoremT.rowGap x)

theorem cross_pairs_of_unglued (hRows : UngluedPairRows) : AssemblyView.CrossAssemblyPairs := by
  intro x src e σ β hfwd he X Lay V C Γ m mask hD i j hi hj hij hsep
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  rcases FanGlue.unglued_or_fan (Labels.mesh x) _ (Labels.mesh_valid x src hx) hr i j hi hj with hu|hfan
  · rcases hRows x src e σ β ⟨hx,hd,hσ,hT,hβ⟩ he X Lay V C Γ hD i j hi hj hij hsep hu with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr hfan))

/-- Disjointness of actual fan pairs only on the forward masks in U(b). -/
def ForwardWeakFans : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    let m := Labels.mesh x
    let mask := FwdC.fwd m x e σ β
    ∀ (X0 : Fib.RLayout), SectionI.TheoremT.Unfolding (CT.trIn m mask) X0 →
    ∀ i j, i<CT.trF m mask → j<CT.trF m mask → i≠j →
      FwdB2.FanT m mask i j → InteriorsDisjoint (X0 i) (X0 j)

theorem ub_from_forward_fans (hRows : ForwardPairRows) (hFans : ForwardWeakFans) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior := by
  intro x src hx e σ β he hσ hT hβ
  have hd := Assembly.weakExterior_decodes x src hx e he
  have hfwd : Fib.DecodedForward x src e σ β := ⟨hx,hd,hσ,hT,hβ⟩
  obtain ⟨X,Lay,V,C,Γ,hD,hC,hΓ⟩ := TheoremT.fwd_reference_spec x src e σ β hfwd
  obtain ⟨X0,hu,hI,hTF,hccw,hAU,_⟩ := hD.to_data
  apply FwdB2.check_of_tree Ext.coeffHeight Labels.body_valid x src hx e σ β hd hσ hT hβ X0 hu
  intro i j hi hj hij
  have back (h : InteriorsDisjoint (X i) (X j)) : InteriorsDisjoint (X0 i) (X0 j) :=
    fun p ⟨ha,hb⟩ => h p ⟨(hI i hi p).mpr ha,(hI j hj p).mpr hb⟩
  rcases hRows x src e σ β hfwd he X Lay V C Γ hD i j hi hj hij with h|h|h|h
  · exact back h.2
  · exact back (FwdB.certAny_disjoint _ X Lay V _ C Γ hTF hAU hccw i j hi hj _ _ hC hΓ h)
  · exact back (FwdB.disj_symm _ _ (FwdB.certAny_disjoint _ X Lay V _ C Γ hTF hAU hccw j i hj hi _ _ hC hΓ h))
  · exact hFans x src e σ β hfwd he X0 hu i j hi hj hij h

/-- In the weak fan branch, only pairs beyond two adjacent hinges outside one
assembly require a geometric check, and just on the deterministic candidate. -/
def CandidateWeakFans : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    let m := Labels.mesh x
    let mask := FwdC.fwd m x e σ β
    let I := CT.trIn m mask
    ∀ i j, i<I.length → j<I.length → i≠j →
      ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) →
      ¬FwdB2.JoinedT m mask i j →
      ¬ShortRecordFan.TwoHinge m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) → FwdB2.FanT m mask i j →
      InteriorsDisjoint (DeterministicTreeChecker.candidate I i) (DeterministicTreeChecker.candidate I j)

theorem weak_fans_of_candidate (hFans : CandidateWeakFans) : ForwardWeakFans := by
  intro x src e σ β hfwd he m mask X0 hu i j hi hj hij hfan
  let I := CT.trIn m mask
  by_cases hs : Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j)
  · exact AssemblyView.same_assembly_record_disjoint x src e σ β hfwd he X0 hu i j hi hj hij hs
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσ hT hβ
  have hv : DeterministicTreeChecker.InputValid I := records_valid m mask _ (Labels.mesh_valid x src hx) hr
  by_cases hjoin : FwdB2.JoinedT m mask i j
  · rcases hjoin with ⟨h0,hp⟩|⟨h0,hp⟩
    · exact hp ▸ CandidateGeometry.unfolding_parent_pair I hv X0 hu j h0 hj
    · exact FwdB.disj_symm _ _ (hp ▸ CandidateGeometry.unfolding_parent_pair I hv X0 hu i h0 hi)
  · by_cases hshort : ShortRecordFan.TwoHinge m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j)
    · exact ShortRecordFan.record_disjoint (Labels.data x) m (Labels.mesh_from_data x src hx)
        mask hr X0 hu i j hi hj hij hshort
    · exact (CandidateGeometry.candidate_pair_iff I hv X0 hu i j hi hj).mpr
        (hFans x src e σ β ⟨hx,hd,hσ,hT,hβ⟩ he i j hi hj hij hs hjoin hshort hfan)

/-- All fan geometry remaining here concerns fixed checker candidates, with
the actual forward exterior and solution/routing words still arbitrary. -/
theorem forward_contact_of_candidate_fans (hRows : UngluedPairRows) (hFans : CandidateWeakFans)
    (hRays : ForwardFanRays) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior ∧
      Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior ∧
      Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior := by
  have inv := AssemblyView.pair_rows_of_cross_assembly (cross_pairs_of_unglued hRows)
  exact ⟨ub_from_forward_fans inv (weak_fans_of_candidate hFans),
    strong_vertex_of_fan_rays hRays,strong_unglued_of_rows inv⟩

end ConvexUnfolding.SectionJ.SharedCoverage


#print axioms ConvexUnfolding.SectionJ.SharedCoverage.forward_contact_of_candidate_fans
