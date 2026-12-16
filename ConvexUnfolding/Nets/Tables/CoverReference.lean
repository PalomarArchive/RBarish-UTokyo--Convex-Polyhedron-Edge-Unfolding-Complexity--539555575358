module

public import ConvexUnfolding.Nets.Tables.CoverShadow

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Terminal reference coverage, including the replaced macro root

The source splice removes only the macro root. Its coordinates are covered by
their actual macro registers; every other reference coordinate belongs to the
final splice. The checked inverse reference permutation transfers this property
to the terminal paired history, without evaluating that history.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionC
open DividedDifference (Expr)
open ExprSafety (E3)
open LiteralStellarBirth (EFacet)
open CircuitProgram (Node)
open PairedHistory (Cell)
open KeyedInterpreter (State)
open LookupAssociation (Frame)
open FixedAssociation (fixedOperations)
open ReferenceEmission (referenceCells)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice)

def MacroSubterm (e : Expr) : Prop :=
  ∀ env, CircuitProgram.run [] MacroCircuitData.program=some env →
    ∃ n, n∈env ∧ ESub e n.expression

def RegisterCovered (fs : List EFacet) (e : Expr) : Prop :=
  MacroSubterm e ∨ FacetSubterm fs e

theorem registerCovered_closed (fs : List EFacet) : SubtermClosed (RegisterCovered fs) := by
  intro e q he hq
  rcases hq with hq|hq
  · exact Or.inl (fun env hr => by
      obtain ⟨n,hn,hsub⟩ := hq env hr
      exact ⟨n,hn,esub_trans he hsub⟩)
  · exact Or.inr (facetSubterm_trans he hq)

theorem macro_node_subterm (env : List Node) (henv : CircuitProgram.run [] MacroCircuitData.program=some env)
    (n : Node) (hn : n∈env) : MacroSubterm n.expression := by
  intro env' hr
  have he : env'=env := Option.some.inj (hr.symm.trans henv)
  rw [he]
  exact ⟨n,hn,esub_refl _⟩

theorem idx3_covered (P : Expr → Prop) (env : List Node) (r : R3) (p : E3)
    (hr : Idx3 env r p) (henv : ∀ n, n∈env → P n.expression) :
    ∀ e, e∈pointCoords p → P e := by
  have hidx : ∀ i e, IdxN env i e → P e := by
    intro i e ⟨n,hn,he⟩
    rw [← he]
    exact henv n (List.mem_of_getElem? hn)
  intro e he
  simp only [pointCoords,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact hidx _ _ hr.1
  · exact hidx _ _ hr.2.1
  · exact hidx _ _ hr.2.2

theorem macro_root_covered (fs : List EFacet) (env : List Node)
    (henv : CircuitProgram.run [] MacroCircuitData.program=some env) :
    FacetCovered (RegisterCovered fs) (FixedSourceBoundary.rootFacet env) := by
  have hp : ∀ n, n∈env → RegisterCovered fs n.expression :=
    fun n hn => Or.inl (macro_node_subterm env henv n hn)
  have h0 := idx3_covered _ _ _ _ (macro_root_idx henv 0 (by decide)) hp
  have h1 := idx3_covered _ _ _ _ (macro_root_idx henv 1 (by decide)) hp
  have h2 := idx3_covered _ _ _ _ (macro_root_idx henv 2 (by decide)) hp
  have hn := idx3_covered _ _ _ _
    (idx3_expression3 (env_length henv) (r:=(20,21,23)) (by decide)) hp
  intro e he
  simp only [faceCoords,FixedSourceBoundary.rootFacet,List.mem_append] at he
  rcases he with ((he|he)|he)|he
  · exact h0 e he
  · exact h1 e he
  · exact h2 e he
  · exact hn e he

theorem mem_head_or_drop {α : Type} {as : List α} {a c : α}
    (hh : as[0]?=some a) (hc : c∈as) : c=a ∨ c∈as.drop 1 := by
  cases as with
  | nil => contradiction
  | cons b bs =>
    have he : b=a := Option.some.inj hh
    simpa only [List.mem_cons,he,List.drop_succ_cons,List.drop_zero] using hc

theorem reference_terminal_covered (fs source : List EFacet) (env : List Node)
    (henv : CircuitProgram.run [] MacroCircuitData.program=some env)
    (n : Nat) (relief : Nat → Rat) (cs : List Cell) (last : State) (hlen : cs.length=1798)
    (hkey : KeyedInterpreter.history (MacroStores.initial env n) (fixedOperations n relief)=some last)
    (hlab : cs.map Cell.labels=FixedGuardData.labels14.map (HistoryPlan.mapLabels (FixedGuardConstruction.sourceShift n)))
    (hframe : Frame last cs)
    (hsplice : fs=splice ((referenceCells cs hlen).map Cell.facet) source) :
    ∀ c, c∈cs → FacetCovered (RegisterCovered fs) c.facet := by
  apply ReorderedEmission.reorder_backward cs hlen ReferenceOrderChecks.forward ReferenceOrderChecks.backward
    ReferenceEmission.turn ReferenceOrderChecks.forward_backward (FacetCovered (RegisterCovered fs))
    (fun r f h => (facetCovered_rotate _ r f).mp h)
  intro c hc
  have hhead := ConvexUnfolding.SectionD.SourceReferenceSplice.referenceCells_root env n relief
    cs last hlen hkey hlab hframe
  change c∈referenceCells cs hlen at hc
  rcases mem_head_or_drop hhead hc with rfl|hc
  · exact macro_root_covered fs env henv
  · have hcm : c.facet∈((referenceCells cs hlen).map Cell.facet).drop 1 := by
      rw [← List.map_drop]
      exact List.mem_map_of_mem hc
    have hf : c.facet∈fs := by
      rw [hsplice,ConvexUnfolding.SectionD.SourceReferenceSplice.splice_mem]
      exact Or.inr hcm
    exact fun e he => Or.inr ⟨c.facet,hf,e,he,esub_refl _⟩

theorem regCover_of_covered (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (nodes : List Node)
    (h : ∀ n, n∈nodes → RegisterCovered o.facets n.expression) : RegCover o nodes := by
  intro i n hn
  rcases h n (List.mem_of_getElem? hn) with hm|⟨f,hf,e,he,hsub⟩
  · exact Or.inl hm
  · exact Or.inr ⟨f,hf,e,faceCoords_mem_facetExprs he,hsub⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.reference_terminal_covered
