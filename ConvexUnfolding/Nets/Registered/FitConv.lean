module

public import ConvexUnfolding.Nets.Registered.CoreAssembly2
public import ConvexUnfolding.Nets.Body.RegisterBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# From CON's `ratBits` bounds to REG's `ratSize` budgets

Module `ConvexUnfolding.Nets.Registered.FitConv`.

Proved:
* `natBits_length : (natBits n).length = bitLength n`;
* `ratSize_le : ratSize q ≤ 2 * Con.ratBits q`;
* `regBound_nodesFit`: if every register expression of `nodes` satisfies CON's `RegBound B u` (as a
  whole expression), then `NodesFit (budget word of length ≥ 2B) nodes u`.

This is the conversion part of the `EvalFitG`/`EvalFitC` discharge. The identification of the
registers of `constructW`'s program with subexpressions of the final facet expressions (and a bound for
the macro-prefix registers that are not under any final facet) is **not** proved here; see
the design notes.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open ConvexUnfolding.SectionC.CircuitProgram (Node)
open ConvexUnfolding.SectionI.Interface (W)

theorem natBits_length : ∀ n : Nat, (natBits n).length=SectionB.FiniteSchedule.bitLength n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBits SectionB.FiniteSchedule.bitLength
    by_cases h : n=0
    · simp [h]
    · simp only [h,dite_false,ite_false,List.length_cons]
      have h2 := ih (n/2) (by omega)
      rw [h2]
      unfold SectionB.FiniteSchedule.bitLength
      rw [Nat.log2_def n]
      by_cases h1 : 2≤n
      · have : n/2≠0 := by omega
        simp [this,h1]
      · have : n/2=0 := by omega
        simp [this,h1]

theorem ratSize_le (q : Rat) : ratSize q≤2*Con.ratBits q := by
  unfold ratSize Con.ratBits
  rw [natBits_length,natBits_length]
  omega

theorem regBound_nodesFit (B : W) (nodes : List Node) (u : Rat) (b : Nat) (hb : 2*b≤B.length)
    (h : ∀ (i : Nat) (n : Node), nodes[i]?=some n →
      Con.ratBits (SectionC.PointwiseEvaluation.value u n.expression)≤b) : NodesFit B nodes u := by
  intro i n hn
  have := ratSize_le (SectionC.PointwiseEvaluation.value u n.expression)
  have := h i n hn
  omega

end ConvexUnfolding.SectionI.Reg
