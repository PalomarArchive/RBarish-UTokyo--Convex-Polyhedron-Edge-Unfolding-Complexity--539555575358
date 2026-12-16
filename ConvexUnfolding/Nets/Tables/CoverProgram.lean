module

public import ConvexUnfolding.Nets.Registered.ConstructFinal
public import ConvexUnfolding.Nets.Registered.EvalFitAssembly
public import ConvexUnfolding.Nets.Registered.CoverCompile

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual constructor program and uniqueness of its represented nodes

CoverBase,EvalFitAssembly}.lean.

The word-level constructor exposes its exact fullProg instruction stream.
Consequently every CircuitsRep witness has the nodes of that stream's successful
run. The remaining coverage obligation concerns those actual instructions;
coverage itself is not asserted by this module.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open Complexity
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-- The encoded instruction stream of the constructor, before hiding it inside
the existential `CircuitsRep` specification. -/
theorem constructWOf_program (reliefW samplesW : W → W) (H : W → Nat)
    (hr : ReliefWSpec reliefW H) (hs : SamplesWSpec samplesW H)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ∃ ws fws,
      constructWOf reliefW samplesW (pairWords x (List.replicate (H x) true))=
        pairWords (encodeList ws) (encodeList fws) ∧
      ListRel InstrRep ws
        (fullProg (Con.relief (srcN x) (srcT x)
          (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))))
          (actG x (SectionB.FiniteSchedule.compressionBits (H x)))
          (actGs x (SectionB.FiniteSchedule.compressionBits (H x)))) := by
  obtain ⟨rws,hrw,hrrel⟩ := hr x src hx
  obtain ⟨sws,hsw,hsrel⟩ := hs x src hx
  obtain ⟨g,gws,hgw,hg,hgs⟩ := Reg3.gradW_first_tail rootSW _ rootSW_rep sws _ hsrel
  generalize ha : pairWords x (List.replicate (H x) true)=a at hrw hsw ⊢
  have hgF : gradF samplesW a=pairWords g (encodeList gws) := by
    simp only [gradF,Function.comp_apply,pairWith,constWord,hsw]; exact hgw
  have hlen : rws.length=baseBlocks.length := by
    rw [lr_length hrrel,baseBlocks_length,List.length_map,List.length_range]
  obtain ⟨fws,hfws,_⟩ := srcFacetsW_spec g gws
  unfold constructWOf
  rw [constructWGen_apply,hgF,histPartW_spec reliefW a rws hrw hlen,srcPartW_spec,hfws,Reg3.spliceW_spec,
    ← Reg3.encodeList_append,← Reg3.encodeList_append,← List.append_assoc]
  refine ⟨_,_,rfl,?_⟩
  exact lr_append' (lr_append' (lr_instrWords _) (histWs_rep _ hrrel))
    (srcWords_rep g gws _ _ hg hgs)

theorem constructW_program (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    ∃ ws fws,
      constructW (pairWords x (List.replicate (H x) true))=
        pairWords (encodeList ws) (encodeList fws) ∧
      ListRel InstrRep ws
        (fullProg (Con.relief (srcN x) (srcT x)
          (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))))
          (actG x (SectionB.FiniteSchedule.compressionBits (H x)))
          (actGs x (SectionB.FiniteSchedule.compressionBits (H x)))) :=
  constructWOf_program Reg3.reliefW Reg3.samplesW H (Reg3.reliefW_spec H) (samplesW_specR H)
    x src hx

/-- Every representation uses the unique node list of the actual full program. -/
theorem constructW_nodes (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o) :
    ∃ nodes,
      SectionC.CircuitProgram.run []
        (fullProg (Con.relief (srcN x) (srcT x)
          (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))))
          (actG x (SectionB.FiniteSchedule.compressionBits (H x)))
          (actGs x (SectionB.FiniteSchedule.compressionBits (H x))))=some nodes ∧
      ∀ nodes', CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes' o.facets →
        nodes'=nodes := by
  obtain ⟨nodes,hrun,_⟩ := construct_fun x src hx _ _ o ho
  obtain ⟨ws,fws,hword,hprog⟩ := constructW_program H x src hx
  exact ⟨nodes,hrun,fun nodes' hc => circuitsRep_nodes hword hprog hrun hc⟩

/-- Reduce the universal representation quantifier to syntactic coverage of the
one instruction stream emitted by the concrete constructor. -/
theorem regCoverAll_of_fullProg (H : W → Nat)
    (h : ∀ x src, BinarySource.parse x=some src → ∀ o, Con.reference H x=some o →
      ∀ nodes, SectionC.CircuitProgram.run []
        (fullProg (Con.relief (srcN x) (srcT x)
          (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))))
          (actG x (SectionB.FiniteSchedule.compressionBits (H x)))
          (actGs x (SectionB.FiniteSchedule.compressionBits (H x))))=some nodes → RegCover o nodes) :
    RegCoverAll constructW H := by
  intro x src hx o ho nodes hc
  obtain ⟨actual,hr,hu⟩ := constructW_nodes H x src hx o ho
  have he := hu nodes hc
  rw [he]
  exact h x src hx o ho actual hr

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.constructW_nodes
#print axioms ConvexUnfolding.SectionJ.Registered.regCoverAll_of_fullProg
