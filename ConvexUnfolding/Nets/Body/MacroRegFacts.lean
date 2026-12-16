module

public import ConvexUnfolding.Nets.Body.MacroHeights

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Input-independent bounds on every register of the macro program (`macro_reg_facts`)

Module `ConvexUnfolding.Nets.Body.MacroRegFacts`, namespace
`ConvexUnfolding.SectionI.Con`. Requested by REG (the design notes §4, "To CON2").

**Proved (no hypotheses), with explicit numerals `U = 104561105`, `c = 3251660959858021361178`:**
* `macro_reg_facts_explicit`: for every register `n = env[i]` of `run [] MacroCircuitData.program`,
  `UB n.annotation 104561105`, `ratBits` of the jet value and of the jet slope `≤ c`, and
  `ratBits (value u n.expression) ≤ c·(W+1)` whenever `Height W u`.
* `macro_reg_facts`: exactly the shape requested in the design notes (`∃ U c, …`).
* `macro_reg_facts_prefix`: the same facts for the registers `i < MacroCircuitData.program.length` of any
  run `run [] (MacroCircuitData.program ++ rest)` (the macro-prefix registers of REG's `fullProg`).

Nothing is evaluated by the kernel here. Everything comes from CON2's `macro_regs_all`
(`ConvexUnfolding.Nets.Body.MacroHeights`: the 1,619-register annotation table check `macro_table_ub`, `U0C = 104561105`, and the
literal height table `macroHTable`, `PM = 7541324813229314871`, `QM = 3251660959858021359002`,
`Height (PM·W + QM + 2175)` for value, jet value and jet slope). Here `c = QM + 2176 ≥ PM`, and
`ratBits q ≤ B + 1` for `Height B q` (`ratBits_of_height`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.PointwiseEvaluation (value)

theorem macro_value_arith (W r : Nat) (h : r≤7541324813229314871*W+3251660959858021359002+2175+1) :
    r≤3251660959858021361178*(W+1) := by
  omega

/-- **Every macro register, explicit numerals.** -/
theorem macro_reg_facts_explicit : ∀ env : List Node, run [] MacroCircuitData.program=some env →
    ∀ (i : Nat) (n : Node), env[i]?=some n → UB n.annotation 104561105 ∧
      ratBits n.annotation.jet.value≤3251660959858021361178 ∧
      ratBits n.annotation.jet.slope≤3251660959858021361178 ∧
      ∀ (u : Rat) (W : Nat), Height W u → ratBits (value u n.expression)≤3251660959858021361178*(W+1) := by
  intro env hrun i n hi
  have hx : MacroCircuitLift.expressionAt env i=n.expression := by
    unfold MacroCircuitLift.expressionAt; rw [hi]; rfl
  have hc : annotate n.expression=some n.annotation :=
    run_correct [] _ env (by simp) hrun n (List.mem_of_getElem? hi)
  have hj : n.annotation.jet=totalJet n.expression := annotate_jet_eq _ _ hc
  have h0 := macro_regs_all env hrun 0 0 height_zero i
  rw [hx] at h0
  obtain ⟨a,ha,hub⟩ := allSub_top _ h0.1
  rw [hc] at ha
  cases Option.some.inj ha
  have hp0 := allSub_top _ h0.2
  have hjv := ratBits_of_height _ _ hp0.2.1
  have hjs := ratBits_of_height _ _ hp0.2.2
  rw [←hj] at hjv hjs
  unfold macroB PM QM at hjv hjs
  refine ⟨by unfold U0C at hub; exact hub,by omega,by omega,?_⟩
  intro u W hu
  have hW := macro_regs_all env hrun u W hu i
  rw [hx] at hW
  have hv := ratBits_of_height _ _ (allSub_top _ hW.2).1
  unfold macroB PM QM at hv
  exact macro_value_arith W _ hv

/-- **`macro_reg_facts`** in exactly the shape of the design notes §4. -/
theorem macro_reg_facts : ∃ U c, ∀ env : List Node, run [] MacroCircuitData.program=some env →
    ∀ (i : Nat) (n : Node), env[i]?=some n → UB n.annotation U ∧ ratBits n.annotation.jet.value≤c ∧
      ratBits n.annotation.jet.slope≤c ∧ ∀ (u : Rat) (W : Nat), Height W u → ratBits (value u n.expression)≤c*(W+1) :=
  ⟨104561105,3251660959858021361178,macro_reg_facts_explicit⟩

/-- Running a concatenated program from `[]` runs the first part first. -/
theorem macro_run_split (rest : List Instruction) : ∀ (p : List Instruction) (env nodes : List Node),
    run env (p++rest)=some nodes → ∃ mid, run env p=some mid ∧ run mid rest=some nodes
  | [], env, nodes, h => ⟨env,rfl,h⟩
  | i::p, env, nodes, h => by
    unfold run at h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mid,h1,h2⟩ := macro_run_split rest p _ _ h
    refine ⟨mid,?_,h2⟩
    unfold run
    rw [hn]
    exact h1

/-- **The macro-prefix registers of any run `run [] (program ++ rest)`.** -/
theorem macro_reg_facts_prefix (rest : List Instruction) (nodes : List Node)
    (hrun : run [] (MacroCircuitData.program++rest)=some nodes) :
    ∀ (i : Nat) (n : Node), i<MacroCircuitData.program.length → nodes[i]?=some n → UB n.annotation 104561105 ∧
      ratBits n.annotation.jet.value≤3251660959858021361178 ∧
      ratBits n.annotation.jet.slope≤3251660959858021361178 ∧
      ∀ (u : Rat) (W : Nat), Height W u → ratBits (value u n.expression)≤3251660959858021361178*(W+1) := by
  intro i n hi hn
  obtain ⟨mid,h1,h2⟩ := macro_run_split rest _ [] nodes hrun
  obtain ⟨t,ht⟩ := run_prefix rest mid nodes h2
  have hlen : mid.length=MacroCircuitData.program.length := by
    have := run_length' MacroCircuitData.program [] mid h1
    simpa using this
  have hmid : mid[i]?=some n := by
    rw [ht,List.getElem?_append_left (by omega)] at hn; exact hn
  exact macro_reg_facts_explicit mid h1 i n hmid

end ConvexUnfolding.SectionI.Con
