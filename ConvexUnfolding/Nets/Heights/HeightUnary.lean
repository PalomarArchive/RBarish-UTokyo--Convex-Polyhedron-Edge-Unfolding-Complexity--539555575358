module

public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Nets.Assembly.SourceShape

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `heightUW`: the coefficient height written in unary

Module `ConvexUnfolding.Nets.Heights.HeightUnary`,
namespace `ConvexUnfolding.SectionI.Ext`.

The registered program needs `H` in unary (the active-guard parameter `ξ = 2^-(2H+12)` has `2H+13` bits, and
`ReliefSelection.Programs.xiW` reads `H` as the input length). `heightUW x` is the word
`true^(coeffHeight x)`, computed as the registered iteration
`iterateWith appendStep (constWord true^1413866) id`, where `appendStep w = w ++ true^528`
(`SourceShape.catW`). The constant initial word has 1,413,866 cells: a constant-size (but
large) machine, never executed.

Proved for **every** input word: `heightUW_polyTime : PolyTime heightUW`,
`heightUW_length : (heightUW x).length = coeffHeight x`, `heightUW_all_true`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionH.Reduction.SourceShape (catW catW_spec catW_polyTime)
open ConvexUnfolding.SectionI.Interface (W)

/-- One round: append `528` cells `true`. -/
def appendStep : Word → Word := catW (fun w => w) (constWord (List.replicate 528 true))

theorem appendStep_eq (a : Word) : appendStep a=a++List.replicate 528 true := by
  rw [appendStep,catW_spec]; rfl

theorem appendStep_length (a : Word) : (appendStep a).length≤a.length+528 := by
  rw [appendStep_eq,List.length_append,List.length_replicate]; exact Nat.le_refl _

theorem appendStep_polyTime : PolyTime appendStep :=
  catW_polyTime _ _ polyTime_id (constWord_polyTime _)

theorem iter_appendStep (n : Nat) (a : Word) :
    iter appendStep n a=a++List.replicate (528*n) true := by
  induction n generalizing a with
  | zero => rw [Nat.mul_zero,List.replicate_zero,List.append_nil]; rfl
  | succ n ih =>
    rw [iter_succ,ih,appendStep_eq,List.append_assoc,List.replicate_append_replicate]
    congr 2
    rw [Nat.mul_succ]; omega

/-- **The unary coefficient height**: `true^(coeffHeight x)`. -/
def heightUW : W → W :=
  iterateWith appendStep (constWord (List.replicate 1413866 true)) (fun w => w)

theorem heightUW_eq (x : W) : heightUW x=List.replicate (coeffHeight x) true := by
  rw [heightUW,iterateWith,iter_appendStep,coeffHeight_eq]
  simp only [constWord,List.replicate_append_replicate]
  congr 1; omega

theorem heightUW_length (x : W) : (heightUW x).length=coeffHeight x := by
  rw [heightUW_eq,List.length_replicate]

theorem heightUW_all_true (x : W) : ∀ b, b∈heightUW x → b=true := by
  rw [heightUW_eq]; intro b hb; exact List.eq_of_mem_replicate hb

theorem heightUW_polyTime : PolyTime heightUW :=
  iterateWith_polyTime _ _ _
    (iterateWord_polyTime_of_additive appendStep appendStep_polyTime 528 appendStep_length)
    (constWord_polyTime _) polyTime_id

end ConvexUnfolding.SectionI.Ext
