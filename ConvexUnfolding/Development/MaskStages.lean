module

public import ConvexUnfolding.Development.MaskIteration
public import Complexity.Composition

/-! Composition of actual transducer runs whose clocks are both functions
of the original input, with no requirement to reconstruct that input from
the intermediate output. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity

/-- A single machine sends each source word to the corresponding target
word in time polynomial in the specified size of the parameter. -/
def ScaledStage (s : Word → Nat) (source target : Word → Word) : Prop :=
  ∃ M : Machine, ∃ c k : Nat, ∀ x, ∃ t tape,
    t ≤ powerBound c k (s x) ∧
    runInput M t (source x) = some (true,tape) ∧ tape.output = target x

theorem stage_comp (s : Word → Nat) (hs : ∀ x, x.length ≤ s x)
    {f g : Word → Word} (h : ScaledStage s id f) (h' : ScaledStage s f g) :
    ScaledStage s id g := by
  obtain ⟨first,c,k,hfirst⟩ := h
  obtain ⟨second,d,l,hsecond⟩ := h'
  let S := TapeToStacks.compositionMachine first second
  let batch (n : Nat) := 72 * (n + powerBound c k n + powerBound d l n + 1)
  have hbatch : PolynomialBound batch := (PolynomialBound.constant 72).mul
    (((PolynomialBound.identity.add (PolynomialBound.power c k)).add
      (PolynomialBound.power d l)).add (PolynomialBound.constant 1))
  obtain ⟨A,B,hbudget⟩ := StackCompile.polynomialBound_budget S _ hbatch
  refine ⟨StackCompile.compile S,A,B,fun x => ?_⟩
  obtain ⟨t,mid,ht,hr,ho⟩ := hfirst x
  obtain ⟨u,out,hu,hr',ho'⟩ := hsecond x
  rw [← ho] at hr'
  obtain ⟨v,hv,hv'⟩ := TapeToStacks.run_compositionMachine first second t u x mid out hr hr'
  obtain ⟨z,tape,hz,hz',hout⟩ := StackCompile.simulate S v x _ hv'
  have hvb : v ≤ batch (s x) := by
    apply Nat.le_trans hv
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (hs x) ht) hu) _)
  refine ⟨z,tape,Nat.le_trans hz (Nat.le_trans (StackCompile.budget_mono S _ hvb)
    (Nat.le_trans (compileBudget_input_mono S (hs x) _) (hbudget _))),hz',?_⟩
  exact hout.trans ((TapeToStacks.regs_zero out.output [] []).trans ho')

end ConvexUnfolding.FineGrained
