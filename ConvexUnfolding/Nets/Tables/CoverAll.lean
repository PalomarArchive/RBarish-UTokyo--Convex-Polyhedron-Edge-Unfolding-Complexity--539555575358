module

public import ConvexUnfolding.Nets.Tables.CoverReference

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Register coverage for the concrete constructor

One actual fixed-history witness supplies the keyed stores, terminal paired
cells and reference splice. Backwards expression coverage and compiler
subterm coverage cover the complete macro/history/source instruction stream.
Uniqueness of the represented program then discharges `RegCoverAll` for every
height function. No fixed history or final body is expanded by computation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionC
open CircuitProgram (Node)
open PairedHistory (Cell)
open FixedAssociation (fixedOperations)
open SourceRootedFan (rootedFan macroSourceFan)
open SourceRootAdapter (macroRoot0 macroRoot1 macroRoot2)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice)

theorem fullProg_regCover (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (L : Nat) (xi : Rat)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output)
    (ho : referenceOf Con.relief x L xi=some o) (nodes : List Node)
    (hr : CircuitProgram.run []
      (fullProg (Con.relief (srcN x) (srcT x) xi) (actG x L) (actGs x L))=some nodes) :
    RegCover o nodes := by
  obtain ⟨p,hp,_,_,_,henv,hkey,hread,_⟩ := Con.construct_spec x src hx L xi
  have he : p=o := Con.output_unique _ _ _ p o hp ho
  subst he
  obtain ⟨_,hT,hN,hW,hN0,_⟩ := Con.source_link x src hx L xi p ho
  obtain ⟨cs,last,hpaired,hkey',hlab,_,_,hframe,_,_,_⟩ :=
    FixedAssociation.fixed_keyed_association p.environment (srcN x) (Con.relief (srcN x) (srcT x) xi)
  have hlast : last=p.fixedState := Option.some.inj (hkey'.symm.trans hkey)
  subst hlast
  have hlen : cs.length=1798 := by
    have h := congrArg List.length hlab
    simpa only [List.length_map,FixedGuardData.final_face_count] using h
  have hkeyW : KeyedInterpreter.history (MacroStores.initial p.environment p.compiled.weights.length)
      (fixedOperations p.compiled.weights.length (Con.relief (srcN x) (srcT x) xi))=some p.fixedState := by
    rw [hN]
    exact hkey
  have hlabW : cs.map Cell.labels=FixedGuardData.labels14.map
      (HistoryPlan.mapLabels (FixedGuardConstruction.sourceShift p.compiled.weights.length)) := by
    rw [hN]
    exact hlab
  have hsplice : p.facets=splice ((ReferenceEmission.referenceCells cs hlen).map Cell.facet)
      (macroSourceFan p.environment p.compiled.target L p.compiled.weights
        (SourceFinitePrecision.initialBits p.compiled.target p.compiled.weights.length L)) := by
    have hsp := ConvexUnfolding.SectionD.SourceReferenceSplice.splice_reads p.environment p.compiled.target L
      p.compiled.weights (SourceFinitePrecision.initialBits p.compiled.target p.compiled.weights.length L)
      (Con.relief (srcN x) (srcT x) xi) cs p.fixedState hlen hkeyW hlabW hframe hN0
    exact Con.readFaces_det _ _ _ _ hread hsp
  have hout := reference_terminal_covered p.facets _ p.environment henv (srcN x)
    (Con.relief (srcN x) (srcT x) xi) cs p.fixedState hlen hkey hlab hframe hsplice
  have hcov := keyedCov_of_paired (RegisterCovered p.facets) (registerCovered_closed p.facets)
    (fixedOperations (srcN x) (Con.relief (srcN x) (srcT x) xi))
    (MacroStores.initial p.environment (srcN x)) (MacroStores.seedCells p.environment (srcN x)) cs
    (FixedGuardData.macroVertices.map (FixedGuardConstruction.sourceShift (srcN x)))
    (MacroStores.initial_frame p.environment (srcN x)) (MacroStores.seed_simple p.environment (srcN x))
    (MacroStores.seed_distinct p.environment (srcN x)) (MacroStores.initial_domain p.environment (srcN x))
    (FixedAssociation.fixed_operations_fresh (srcN x) (Con.relief (srcN x) (srcT x) xi)) hpaired hout
  obtain ⟨S1,nodes1,hS1,hrel1,hcov1⟩ := sHistoryR_covered (RegisterCovered p.facets)
    (registerCovered_closed p.facets) _ (shadowInit_rel (srcN x) henv) hkey
    (histAnn_of_good _ _ (fixed_keyedGood _ henv _ _)) hcov
    (fun n hn => Or.inl (macro_node_subterm p.environment henv n hn))
  have hprog := (hist_structure (srcN x) (Con.relief (srcN x) (srcT x) xi) S1 hS1).1
  have hrun1 := hrel1.1
  have hlen1 : nodes1.length=histLen := by
    rw [run_length _ _ _ hrun1,hprog]
    simp only [List.length_nil,Nat.zero_add]
    exact histLen_eq _
  unfold fullProg at hr
  rw [run_append,← hprog,hrun1,Option.bind_some,← hlen1] at hr
  obtain ⟨new,hnew,hsource⟩ := srcProg_sub (macroRoot0 p.environment) (macroRoot1 p.environment)
    (actGs x L) (actG x L) (macroRoot2 p.environment) nodes1 nodes hr
  have hms : macroSourceFan p.environment p.compiled.target L p.compiled.weights
      (SourceFinitePrecision.initialBits p.compiled.target p.compiled.weights.length L)=
      rootedFan (macroRoot0 p.environment) (macroRoot1 p.environment) (macroRoot2 p.environment)
        (actG x L) (actGs x L) := by
    unfold macroSourceFan actG actGs actSamples
    rw [hT,hW]
  have hmem : ∀ f, f∈rootedFan (macroRoot0 p.environment) (macroRoot1 p.environment)
      (macroRoot2 p.environment) (actG x L) (actGs x L) → f∈p.facets := by
    intro f hf
    rw [← hms] at hf
    rw [hsplice,ConvexUnfolding.SectionD.SourceReferenceSplice.splice_mem]
    exact Or.inl hf
  apply regCover_of_covered p nodes
  intro n hn
  rw [hnew] at hn
  rcases List.mem_append.mp hn with hn|hn
  · exact hcov1 n hn
  · exact Or.inr (facetSubterm_mono hmem (hsource n hn))

/-- Every represented node of the actual constructor is covered, for arbitrary
height functions and all valid source words. -/
theorem regCoverAll (H : W → Nat) : RegCoverAll constructW H := by
  apply regCoverAll_of_fullProg H
  intro x src hx o ho nodes hr
  exact fullProg_regCover x src hx _ _ o ho nodes hr

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.fullProg_regCover
#print axioms ConvexUnfolding.SectionJ.Registered.regCoverAll
