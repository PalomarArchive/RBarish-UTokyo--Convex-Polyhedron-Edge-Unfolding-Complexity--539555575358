module

public import ConvexUnfolding.Machines.RegisteredIteration

/-! Quantitative execution of bounded iteration on a framed pair.
The machine and its polynomial are uniform; the intermediate state bound
is local to each individual input and need not be polynomial in its length. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity Complexity.StackProgram Complexity.StackWords
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionF.RegisteredIteration

theorem compileBudget_input_mono (S : StackMachine.Machine) {n m : Nat}
    (h : n ≤ m) (u : Nat) :
    StackCompile.budget S n u ≤ StackCompile.budget S m u := by
  apply Nat.add_le_add
  · unfold StackInit.initBudget
    omega
  · apply Nat.mul_le_mul_left
    exact StackCompile.instructionBudget_mono S (Nat.add_le_add_right h u)

/-- One single-tape machine computes any requested bounded number of iterates
of the given polynomial-time step on paired inputs. The state bound controls
the running time; the computation receives just the state and the counter. -/
theorem iteratePair_clock (f : Word → Word) (hf : PolyTime f) :
    ∃ M : Machine, ∃ c k : Nat, ∀ (a b : Word) (B : Nat),
      (∀ j, j ≤ b.length → (iter f j a).length ≤ B) →
      ∃ t tape, t ≤ powerBound c k ((pairWords a b).length+B) ∧
        runInput M t (pairWords a b) = some (true,tape) ∧
        tape.output = iter f b.length a := by
  obtain ⟨step,sc,sk,hs⟩ := hf
  let p := program step
  let e := encoding step
  let S := PairArithmetic.stack p e
  let batch := bound sc sk (fun n => n)
  let budget := PairArithmetic.budget batch
  have hpoly : PolynomialBound (fun n => StackCompile.budget S n (budget n)) :=
    StackCompile.polynomialBound_budget S budget
      (PairArithmetic.budget_polynomial batch (bound_polynomial sc sk _ PolynomialBound.identity))
  obtain ⟨c,k,hclock⟩ := hpoly
  refine ⟨StackCompile.compile S, c, k, fun a b B hB => ?_⟩
  obtain ⟨u,hu,hex⟩ := loop_runs step sc sk f hs B b a hB
  let w := pairWords a b
  let z := w.length+B
  have hw : w.length = 2*a.length+b.length+1 := by simp [w,pairWords]; omega
  have hBz : B ≤ z := by dsimp [z]; omega
  have hround : roundCost sc sk B ≤ roundCost sc sk z := by
    have hl := powerBound_mono sc sk hBz
    unfold roundCost
    omega
  have hlen : b.length ≤ z := by dsimp [z]; omega
  have hbat : u ≤ batch z := Nat.le_trans hu
    (Nat.add_le_add_right (Nat.mul_le_mul hlen hround) 2)
  have hwhole := StackThreeSAT.exec_branchResult_true StackPair.unpack p (clear leftReg)
    (StackPair.exec_unpack_pair a b) hex
  let v := 8*a.length+4*b.length+12+u
  have hsrun : StackMachine.runInput S v w = some (true,StackPair.unpacked (iter f b.length a) []) :=
    compile_exec (PairArithmetic.encoding e) hwhole
  obtain ⟨t,tape,ht,hr,ho⟩ := StackCompile.simulate S v w _ hsrun
  have hv : v ≤ budget z := by
    change 8*a.length+4*b.length+12+u ≤ 10*z+20+batch z
    dsimp only [z] at *
    omega
  have hwz : w.length ≤ z := Nat.le_add_right .. 
  refine ⟨t,tape,?_,hr,?_⟩
  · exact Nat.le_trans ht (Nat.le_trans (StackCompile.budget_mono _ _ hv)
      (Nat.le_trans (compileBudget_input_mono S hwz _) (hclock z)))
  · exact ho.trans (show StackPair.unpacked (iter f b.length a) [] (0 : Fin 7) = _ by
      simp [StackPair.unpacked, StackPair.input])

end ConvexUnfolding.FineGrained
