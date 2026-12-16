module

public import ConvexUnfolding.Nets.Tables.CoverHistory

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Coverage of the actual relief-register shadow history

The existing shadow execution supplies its exact node/store relation. Compiler
subterm coverage then proves the property of every emitted register, including
the separate relief register. The program, compiler, stores and annotation
definitions remain unchanged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionC
open DividedDifference (Expr)
open ExprSafety (E3)
open LiteralStellarBirth (EFacet)
open CircuitProgram (Node)
open KeyedInterpreter (State Operation readFacet)

theorem sStepR_covered (P : Expr → Prop) (hP : SubtermClosed P)
    {nodes : List Node} {S : SState} {st st' : State} {o : Operation}
    (hrel : SRel nodes S st) (hstep : KeyedInterpreter.step st o=some st')
    (hann : StepAnn st o)
    (hcov : ∀ f, readFacet st o.address.parent=some f →
      P (.const o.birth.relief) ∧ ∀ t, t∈birthTemplates o.birth → P (t.subst (facetSlots f)))
    (hprev : ∀ n, n∈nodes → P n.expression) :
    ∃ S' nodes', sStepR S o=some S' ∧ SRel nodes' S' st' ∧
      ∀ n, n∈nodes' → P n.expression := by
  obtain ⟨S',nodes',hS',hrel'⟩ := sStepR_rel hrel hstep hann
  refine ⟨S',nodes',hS',hrel',?_⟩
  obtain ⟨hrun,_,hpts,hnor⟩ := hrel
  unfold KeyedInterpreter.step at hstep
  obtain ⟨p0,hp0,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨p1,hp1,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨p2,hp2,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨n,hn,hstep⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨r0,hr0,i0⟩ := lookup_rel (hpts _) hp0
  obtain ⟨r1,hr1,i1⟩ := lookup_rel (hpts _) hp1
  obtain ⟨r2,hr2,i2⟩ := lookup_rel (hpts _) hp2
  obtain ⟨rn,hrn,i3⟩ := lookup_rel (hnor _) hn
  let f : EFacet := ⟨p0,p1,p2,n⟩
  let R := o.birth.relief
  have hread : readFacet st o.address.parent=some f := by
    simp [readFacet,hp0,hp1,hp2,hn,f]
  have hpc := hcov f hread
  have hslots := slots_rep i0 i1 i2 i3
  have hlen : nodes.length=S.prog.length := by
    simpa only [List.length_nil,Nat.zero_add] using run_length _ _ _ hrun
  let nR : Node := ⟨.const R,AnalyticCircuit.Annotation.constant R⟩
  have hslotsR : ∀ i, IdxN (nodes++[nR]) (slotsR r0 r1 r2 rn S.prog.length i)
      (extR (facetSlots f) R i) := by
    intro i
    by_cases hi : i=12
    · subst hi
      simp only [slotsR,extR,ite_true]
      rw [← hlen]
      exact ⟨nR,idx_last _ _,rfl⟩
    · simp only [slotsR,extR,hi,ite_false]
      exact idx_extend (hslots i) _
  obtain ⟨code,hcode⟩ : ∃ code : List CircuitProgram.Instruction × List Nat,
      compileList (slotsR r0 r1 r2 rn S.prog.length)
        (birthTemplatesR o.birth.b0 o.birth.b1 o.birth.b2) (S.prog.length+1)=code := ⟨_,rfl⟩
  have hprog : S'.prog=S.prog++(.constant R::code.1) := by
    have h := congrArg (fun s : Option SState => s.map SState.prog) hS'
    simpa [sStepR,sCore,hr0,hr1,hr2,hrn,hcode] using h.symm
  have hr := hrel'.1
  rw [hprog,run_append,hrun,Option.bind_some] at hr
  change CircuitProgram.run (nodes++[nR]) code.1=some nodes' at hr
  rw [← hcode] at hr
  have hlen1 : (nodes++[nR]).length=S.prog.length+1 := by simp [hlen]
  rw [← hlen1] at hr
  obtain ⟨new,he,hnew⟩ := compileList_sub (slotsR r0 r1 r2 rn S.prog.length)
    (extR (facetSlots f) R) (birthTemplatesR o.birth.b0 o.birth.b1 o.birth.b2) (nodes++[nR]) nodes'
    (fun t _ => allVars_of_forall hslotsR t) hr
  intro q hq
  rw [he] at hq
  rcases List.mem_append.mp hq with hq|hq
  · rcases List.mem_append.mp hq with hq|hq
    · exact hprev q hq
    · have heq : q=nR := by simpa only [List.mem_singleton] using hq
      rw [heq]
      exact hpc.1
  · obtain ⟨t,ht,hsub⟩ := hnew q hq
    apply hP hsub
    have ht' : t.subst (extR (facetSlots f) R)∈
        (birthTemplates o.birth).map (fun t => t.subst (facetSlots f)) := by
      rw [← birthTemplatesR_subst]
      exact List.mem_map_of_mem ht
    obtain ⟨u,hu,heq⟩ := List.mem_map.mp ht'
    rw [← heq]
    exact hpc.2 u hu

theorem sHistoryR_covered (P : Expr → Prop) (hP : SubtermClosed P) :
    ∀ (os : List Operation) {nodes : List Node} {S : SState} {st st' : State},
      SRel nodes S st → KeyedInterpreter.history st os=some st' → HistAnn st os →
      KeyedCov P st os → (∀ n, n∈nodes → P n.expression) →
      ∃ S' nodes', sHistoryR S os=some S' ∧ SRel nodes' S' st' ∧
        ∀ n, n∈nodes' → P n.expression := by
  intro os
  induction os with
  | nil =>
    intro nodes S st st' hrel hh _ _ hprev
    cases Option.some.inj hh
    exact ⟨S,nodes,rfl,hrel,hprev⟩
  | cons o os ih =>
    intro nodes S st st' hrel hh hann hcov hprev
    unfold KeyedInterpreter.history at hh
    obtain ⟨st1,hs1,hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨S1,nodes1,hS1,hrel1,hcov1⟩ := sStepR_covered P hP hrel hs1 hann.1 hcov.1 hprev
    obtain ⟨S',nodes',hS',hrel',hcov'⟩ := ih hrel1 hh (hann.2 st1 hs1) (hcov.2 st1 hs1) hcov1
    exact ⟨S',nodes',by simp [sHistoryR,hS1,hS'],hrel',hcov'⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.sHistoryR_covered
