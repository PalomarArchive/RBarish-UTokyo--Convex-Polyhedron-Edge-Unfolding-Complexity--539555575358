module

public import Complexity.Composition
public import ConvexUnfolding.Machines.CleanTape
import Lean.Elab.Tactic.Omega

/-!
A polynomial transducer can precede an arbitrary solver on the project's
single-tape machine. The solver runs its original instructions after a polynomial
prefix; its clock is added exactly once. The stack compiler's ordinary output
postcondition is strengthened here to track the entire physical tape.
-/

@[expose] public section

namespace ConvexUnfolding.FineGrained
open Complexity Complexity.StackSimulation Complexity.StackCompiler

private def RegisterImage {k : Nat} (r : Bool × StackMachine.Registers k) (v : Bool × Tape) :=
  v.1 = r.1 ∧ ((StackEncoding.homeTape r.2).move .right).Equivalent v.2

private theorem controller_image (M : StackMachine.Machine) (fuel : Nat)
    (c : StackMachine.Config M) (result : Bool × StackMachine.Registers M.stacks)
    (hrun : StackMachine.run M fuel c = some result) (capacity : Nat)
    (hroom : Room c.registers fuel capacity) (actual : Tape)
    (hi : (StackEncoding.homeTape c.registers).Equivalent actual) :
    HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
      ((controlEncoding M).encode (.main c.state)) actual (RegisterImage result) := by
  induction fuel generalizing c actual with
  | zero => simp [StackMachine.run] at hrun
  | succ fuel ih =>
    have hlength := StackEncoding.encodeRegisters_length_le c.registers capacity hroom.bound
    have hcost : 4 * (StackEncoding.encodeRegisters c.registers).length + 13 ≤
        instructionBudget M capacity :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 hlength) 13
    cases hc : M.code c.state with
    | halt b =>
      have he : (b, c.registers) = result := by simpa [StackMachine.run, hc] using hrun
      rw [← he]
      have hh := controller_halt M c.state b hc (StackEncoding.homeTape c.registers)
        actual hi (by simp)
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | goto next =>
      simp only [StackMachine.run, hc] at hrun
      have hn := ih ⟨next, c.registers⟩ hrun hroom.next actual hi
      have hh := controller_goto M c.state next hc actual
        (by rw [← hi.read]; simp) (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | push k b next =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      have hin : (regionTape (StackEncoding.before c.registers k)
          (StackEncoding.suffix c.registers k)).Equivalent actual := by
        rw [← homeTape_region]
        exact hi
      have hn : ∀ t, (regionTape (StackEncoding.before c.registers k)
          (.bit b :: StackEncoding.suffix c.registers k)).Equivalent t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main next)) t (RegisterImage result) := by
        intro t ht
        apply ih ⟨next, StackMachine.set c.registers k (b :: c.registers k)⟩
          hrun (hroom.push k b) t
        rw [homeTape_set_region]
        simpa only [List.map_cons, List.cons_append, StackEncoding.suffix] using ht
      have hh := controller_push M c.state next k b hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) (StackEncoding.suffix c.registers k)
        (StackEncoding.suffix_nonblank c.registers k) (StackEncoding.suffix_ne_nil c.registers k)
        actual hin (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | peek k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      obtain ⟨head, rest, hs⟩ : ∃ head rest,
          StackEncoding.suffix c.registers k = head :: rest := by
        cases hs : StackEncoding.suffix c.registers k with
        | nil => exact False.elim (StackEncoding.suffix_ne_nil c.registers k hs)
        | cons a xs => exact ⟨a, xs, rfl⟩
      have hhhead : head ≠ .blank :=
        StackEncoding.suffix_nonblank c.registers k head (by simp [hs])
      have hb : readBranch head e z o = StackMachine.branch (c.registers k) e z o := by
        simpa [hs] using readBranch_suffix c.registers k e z o
      have hin : (regionTape (StackEncoding.before c.registers k) (head :: rest)).Equivalent actual := by
        rw [← hs, ← homeTape_region]
        exact hi
      have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) (head :: rest)).Equivalent t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main (readBranch head e z o))) t (RegisterImage result) := by
        intro t ht
        rw [hb]
        apply ih ⟨StackMachine.branch (c.registers k) e z o, c.registers⟩ hrun hroom.next t
        rw [homeTape_region c.registers k, hs]
        exact ht
      have hh := controller_peek M c.state e z o k hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) head rest hhhead actual hin
        (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | pop k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      cases hx : c.registers k with
      | nil =>
        have hset : StackMachine.set c.registers k [] = c.registers := by
          rw [← hx]
          exact set_current c.registers k
        have hr : StackMachine.run M fuel ⟨e, c.registers⟩ = some result := by
          simpa only [hx, StackMachine.branch, List.tail_nil, hset] using hrun
        obtain ⟨rest, htail⟩ := StackEncoding.tail_eq_cons c.registers k
        have hs : StackEncoding.suffix c.registers k = .sep :: rest := by
          simp [StackEncoding.suffix, hx, htail]
        have hin : (regionTape (StackEncoding.before c.registers k) (.sep :: rest)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) (.sep :: rest)).Equivalent t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main e)) t (RegisterImage result) := by
          intro t ht
          apply ih ⟨e, c.registers⟩ hr hroom.next t
          rw [homeTape_region c.registers k, hs]
          exact ht
        have hh := controller_pop_empty M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) rest actual hin (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega
      | cons b rest =>
        let remaining := rest.map Symbol.bit ++ StackEncoding.tail c.registers k
        have hs : StackEncoding.suffix c.registers k = .bit b :: remaining := by
          simp only [StackEncoding.suffix, hx, List.map_cons, List.cons_append, remaining]
        have hr : StackMachine.run M fuel
            ⟨if b then o else z, StackMachine.set c.registers k rest⟩ = some result := by
          cases b <;> simpa only [hx, StackMachine.branch, List.tail_cons, Bool.false_eq_true,
            ↓reduceIte] using hrun
        have hroom' : Room (StackMachine.set c.registers k rest) fuel capacity := by
          simpa only [hx, List.tail_cons] using hroom.pop k
        have hremaining : ∀ a ∈ remaining, a ≠ .blank := by
          intro a ha
          exact StackEncoding.suffix_nonblank c.registers k a (by simp [hs, ha])
        have hin : (regionTape (StackEncoding.before c.registers k) (.bit b :: remaining)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) remaining).Equivalent t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main (if b then o else z))) t (RegisterImage result) := by
          intro t ht
          apply ih ⟨if b then o else z, StackMachine.set c.registers k rest⟩ hr hroom' t
          rw [homeTape_set_region]
          exact ht
        have hh := controller_pop_bit M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) b remaining hremaining actual hin
          (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        have hslen : (StackEncoding.suffix c.registers k).length = remaining.length + 1 := by
          rw [hs]
          rfl
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega

private theorem simulate_image (S : StackMachine.Machine) (fuel : Nat) (input : Word)
    (result : Bool × StackMachine.Registers S.stacks)
    (hrun : StackMachine.runInput S fuel input = some result) :
    ∃ time tape, time ≤ StackCompile.budget S input.length fuel ∧
      runInput (StackCompile.compile S) time input = some (result.1, tape) ∧
      ((StackEncoding.homeTape result.2).move .right).Equivalent tape := by
  have hroom : Room (StackMachine.initial S input).registers fuel (input.length + fuel) := by
    intro k
    by_cases hk : k = 0 <;> simp [StackMachine.initial, hk]
  have hi : (StackEncoding.homeTape (StackMachine.initial S input).registers).Equivalent
      (StackInit.initialTape S.stacks input) := by
    rw [StackEncoding.homeTape_initial]
    exact Tape.Equivalent.refl _
  obtain ⟨time, ⟨decision, tape⟩, ht, hr, hp⟩ :=
    controller_image S fuel (StackMachine.initial S input) result hrun
      (input.length + fuel) hroom (StackInit.initialTape S.stacks input) hi
  have hb : decision = result.1 := hp.1
  subst decision
  have hseq := sequence_run (StackInit.initMachine S.stacks) (compiledController S)
    (StackInit.initBudget S.stacks input.length) time
    (initial (StackInit.initMachine S.stacks) input) (StackInit.initialTape S.stacks input)
    (result.1, tape) (StackInit.initMachine_run S.stacks input)
    (by simp [StackInit.initialTape]) hr
  refine ⟨StackInit.initBudget S.stacks input.length + time, tape,
    Nat.add_le_add_left ht _, ?_, hp.2⟩
  exact hseq

private theorem normalized_layout (w : Word) :
    (StackEncoding.homeTape (TapeToStacks.regs w [] [])).move .right =
      ⟨[.sep, .blank], w.map Symbol.bit ++ [.sep, .sep, .sep]⟩ := by
  rw [← TapeToStacks.registers_initial, StackEncoding.homeTape,
    StackEncoding.encodeRegisters_initial 2 w]
  rfl

set_option backward.isDefEq.respectTransparency false

/-- Polynomial-time preprocessing on the original tape machine, followed by the
exact target fuel. The decision and complete final tape are preserved up to
explicit trailing blanks, so this works for both deciders and transducers. -/
theorem precompose_clock
    {f : Word → Word} (hf : PolyTime f) (solver : Machine) :
    ∃ M : Machine, ∃ c k, ∀ input fuel decision result,
      runInput solver fuel (f input) = some (decision,result) →
      ∃ time tape, time ≤ powerBound c k input.length + fuel ∧
        runInput M time input = some (decision,tape) ∧ result.Equivalent tape := by
  obtain ⟨first, a, b, hfirst⟩ := hf
  let S := TapeToStacks.normalizedMachine first
  let norm := fun n => 18 * (n + powerBound a b n + 2)
  have hn : PolynomialBound norm := (PolynomialBound.constant 18).mul
    ((PolynomialBound.identity.add (PolynomialBound.power a b)).add (PolynomialBound.constant 2))
  have hp := StackCompile.polynomialBound_budget S norm hn
  have hout := PolynomialBound.identity.add ((PolynomialBound.constant 2).mul
    (PolynomialBound.power a b))
  have hclean := ((PolynomialBound.constant 2).mul hout).add (PolynomialBound.constant 10)
  obtain ⟨c, k, htotal⟩ := hp.add hclean
  let tailMachine := sequenceMachine unpack solver
  refine ⟨sequenceMachine (StackCompile.compile S) tailMachine, c, k, ?_⟩
  intro x fuel decision result hs
  obtain ⟨t, out, ht, hr, hw⟩ := hfirst x
  have hlen := runInput_output_length_le first t x (true,out) hr
  change out.output.length ≤ x.length + 2*t at hlen
  rw [hw] at hlen
  obtain ⟨u, huBound, hnorm⟩ := TapeToStacks.run_normalizedMachine first t x out hr
  rw [hw] at hnorm
  obtain ⟨v, actual, hvBound, hv, himage⟩ := simulate_image S u x
    (true, TapeToStacks.regs (f x) [] []) hnorm
  change ((StackEncoding.homeTape (TapeToStacks.regs (f x) [] [])).move .right).Equivalent
    actual at himage
  rw [normalized_layout] at himage
  let canonical : Tape := ⟨[.sep,.blank], (f x).map Symbol.bit ++ [.sep,.sep,.sep]⟩
  change canonical.Equivalent actual at himage
  have hactual : actual.right ≠ [] := by
    intro he
    have hread := himage.read
    simp only [Tape.read, he, List.headD_nil] at hread
    cases h : f x with
    | nil => simp [canonical, h] at hread
    | cons b bs => simp [canonical, h] at hread
  obtain ⟨e, clean, heBound, he, hrep, hnonempty⟩ := unpack_run (f x)
  obtain ⟨r, hsr, her⟩ := run_some_of_equivalent solver fuel solver.start
    (Tape.ofInput (f x)) clean hrep decision result hs
  have htail : run tailMachine (e+fuel) ⟨tailMachine.start, canonical⟩ = some (decision,r) :=
    sequence_run unpack solver e fuel ⟨unpack.start, canonical⟩ clean (decision,r) he hnonempty hsr
  obtain ⟨r', hsr', her'⟩ := run_some_of_equivalent tailMachine (e+fuel) tailMachine.start
    canonical actual himage decision r htail
  have hlink := sequence_run (StackCompile.compile S) tailMachine v (e+fuel)
    (initial (StackCompile.compile S) x) actual (decision,r') hv hactual hsr'
  refine ⟨v + (e+fuel), r', ?_, hlink, her.trans her'⟩
  have hu' : u ≤ norm x.length := by dsimp only [norm]; omega
  have hv' := Nat.le_trans hvBound (StackCompile.budget_mono S x.length hu')
  have htotal' := htotal x.length
  change StackCompile.budget S x.length (norm x.length) +
    (2 * (x.length + 2 * powerBound a b x.length) + 10) ≤ powerBound c k x.length at htotal'
  omega

end ConvexUnfolding.FineGrained
