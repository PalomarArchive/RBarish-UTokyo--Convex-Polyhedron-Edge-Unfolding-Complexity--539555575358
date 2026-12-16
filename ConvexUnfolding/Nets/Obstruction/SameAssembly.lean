module

public import ConvexUnfolding.Nets.Obstruction.AssemblyView
public import ConvexUnfolding.Nets.Obstruction.SharedCoverage

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Same-assembly pairs in the actual S6 witness of every weakly accepted exterior

The assembly match is proved directly from the constructor labels and the
retained first source rung. The only geometric acceptance used for the pair
comes from the assembly's own X2 view. Full forward acceptance is the
conclusion to which this disjointness contributes.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.AssemblyView

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionH.Reduction.Geometry ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionG.DoubletClassification (srcWord)
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)
open Strong.AsmMatch (asmData_mem viewMatches_body mem_fixedL recover_ne_nil srcWord_bit0)
open PropW.BodyView (body_faces actIdx_lt)

/-- Every enumerated assembly has its actual full-mesh face bounds and agrees
with the physical forward mask on the retained view edges, before acceptance. -/
theorem forward_view_before_check (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : Fib.DecodedForward x src e σ β)
    (l : List (List Nat × List (Nat × Nat))) (hl : Ext.asmData (srcN x) e=some l)
    (d : List Nat × List (Nat × Nat)) (hdl : d∈l) :
    (∀ a∈d.1, a<(Labels.mesh x).faces.length) ∧
      Strong.Restrict.ViewMatches (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) d.1 d.2 := by
  obtain ⟨hx,_,hσ,_,hβ⟩ := hfwd
  obtain ⟨part,hpart,rfl⟩ := asmData_mem _ e l hl d hdl
  have hmd := Labels.mesh_from_data x src hx
  have hlen := (body_faces Ext.coeffHeight x src hx _ hmd).1
  refine ⟨?_,?_⟩
  · intro a ha
    change a∈Ext.viewFaces (srcN x) part at ha
    unfold Ext.viewFaces at ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)
    rw [hlen]
    exact actIdx_lt _ g ((mem_fixedL _ g).mp (hpart.subset hg)).1
  · have hT : 1≤(BinarySource.compileSource src).triples := by
      have h := ExteriorCount.nSrc_pos x src hx
      unfold ExteriorCount.nSrc at h
      omega
    obtain ⟨b,r,hrec⟩ := recover_ne_nil σ (by rw [hσ]; omega)
    obtain ⟨b',r',hβ'⟩ := List.exists_cons_of_length_pos (l:=β) (by rw [hβ]; omega)
    have hs0 : bit (srcWord (ConvexUnfolding.CountingSimplePadding.recover σ) β) 0=true := by
      rw [hrec,hβ']
      exact srcWord_bit0 _ _ _ _
    have hv := viewMatches_body Ext.coeffHeight x src hx (Labels.mesh x) hmd e _ hs0 part hpart
    unfold FwdC.fwd
    rw [show (layoutOf x).posLabel=posLabel (srcN x) from rfl]
    dsimp only
    exact hv

/-- X2's local acceptance gives disjointness in every full record unfolding. -/
theorem same_assembly_record_disjoint (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.weakExterior x e=true)
    (X0 : Fib.RLayout) (hu : SectionI.TheoremT.Unfolding
      (CT.trIn (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β)) X0)
    (i j : Nat) (hi : i<CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β))
    (hj : j<CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β)) (hij : i≠j)
    (hs : Strong.PairClasses.SameAsm (srcN x) e
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) i)
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) j)) :
    InteriorsDisjoint (X0 i) (X0 j) := by
  obtain ⟨l,hl,d,hdl,hf,hg⟩ := hs
  obtain ⟨hA,hvm⟩ := forward_view_before_check x src e σ β hfwd l hl d hdl
  obtain ⟨hx,hd,hσ,hT,hβ⟩ := hfwd
  have hweak := he
  change extAccOf (Ext.extWOfP Assembly.x1Program (Ext.x2WOf Ext.asmW) Assembly.bodyProgram) x e=true at hweak
  rw [Ext.extWOf_asm_meaning Assembly.x1Observation Assembly.x1Program Ext.asmW Assembly.bodyProgram
    Assembly.x1Observation_spec Ext.asmW_spec x src e hx,Bool.and_eq_true] at hweak
  have ha := hweak.2
  unfold Ext.accP at ha
  rw [Assembly.body_parse x src hx,Bool.and_eq_true] at ha
  have hx2 := ha.2
  simp only at hx2
  rw [Ext.x2_eq_asm,hl] at hx2
  simp only [List.all_eq_true] at hx2
  exact records_of_accepted_assembly _ _ (Labels.mesh_valid x src hx)
    (Labels.forward_route x src hx e σ β hd hσ hT hβ) d.1 d.2 hA hvm (hx2 d hdl)
    X0 hu i j hi hj hij hf hg

/-- Class-1 weak disjointness for the concrete, unchanged forward labels and
S6 data, on every accepted exterior and every distinct same-assembly pair. -/
theorem same_assembly_disjoint (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : Fib.DecodedForward x src e σ β) (he : extAccOf Assembly.weakExterior x e=true)
    (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat)
    (hD : Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (i j : Nat) (hi : i<CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β))
    (hj : j<CT.trF (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β)) (hij : i≠j)
    (hs : Strong.PairClasses.SameAsm (srcN x) e
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) i)
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) j)) :
    InteriorsDisjoint (X i) (X j) := by
  obtain ⟨X0,hu,hI,_⟩ := hD.to_data
  exact FwdB2.disjX_of_X0 _ X X0 hI i j hi hj
    (same_assembly_record_disjoint x src e σ β hfwd he X0 hu i j hi hj hij hs)

/-- The numerical inventory has work only on faces outside one common assembly.
At weak-only exteriors, a direct weak proof is also sufficient. -/
def CrossAssemblyPairs : Prop :=
  ∀ x src e σ β, Fib.DecodedForward x src e σ β → extAccOf Assembly.weakExterior x e=true →
    ∀ (X Lay : Fib.RLayout) (V : Fib.RField) (C Γ : Rat),
      let m := Labels.mesh x
      let mask := FwdC.fwd m x e σ β
      Fib.TDataRef x mask X Lay V C Γ →
      ∀ i j, i<CT.trF m mask → j<CT.trF m mask → i≠j →
        ¬Strong.PairClasses.SameAsm (srcN x) e (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) →
        (extAccOf Assembly.strongExterior x e=false ∧ InteriorsDisjoint (X i) (X j)) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) i j (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
        FwdB.CertAny Lay V (SectionI.TheoremT.AdmW 4) j i (TheoremT.sideGap x) (TheoremT.rowGap x) ∨
        FwdB2.FanT m mask i j

theorem pair_rows_of_cross_assembly (hCross : CrossAssemblyPairs) : SharedCoverage.ForwardPairRows := by
  intro x src e σ β hfwd he X Lay V C Γ m mask hD i j hi hj hij
  by_cases hs : Strong.PairClasses.SameAsm (srcN x) e
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) i)
      (FwdB2.mfOf (Labels.mesh x) (FwdC.fwd (Labels.mesh x) x e σ β) j)
  · exact Or.inl ⟨Or.inl hs,same_assembly_disjoint x src e σ β hfwd he X Lay V C Γ hD i j hi hj hij hs⟩
  · rcases hCross x src e σ β hfwd he X Lay V C Γ hD i j hi hj hij hs with h|h
    · exact Or.inl ⟨Or.inr h.1,h.2⟩
    · exact Or.inr h

end ConvexUnfolding.SectionJ.AssemblyView

#print axioms ConvexUnfolding.SectionJ.AssemblyView.same_assembly_disjoint

#print axioms ConvexUnfolding.SectionJ.AssemblyView.pair_rows_of_cross_assembly
