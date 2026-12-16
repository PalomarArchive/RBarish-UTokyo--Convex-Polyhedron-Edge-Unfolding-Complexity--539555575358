module
public import ConvexUnfolding.Machines.Arithmetic.BinaryWords

/-! A deterministic output-count transducer yields a decision machine at linear overhead. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity TargetRuntime.BinaryArithmetic

def scanInstruction {n : Nat} (q : Fin n) : Symbol → Instruction n
  | .bit false => .step (.bit false) .right q
  | .bit true => .halt true
  | _ => .halt false

def extendInstruction (M : Machine) (q : Fin (M.states+1)) (a : Symbol) :
    Instruction (M.states+1+1) :=
  match M.code q a with
  | .halt _ => .step a .stay 0
  | .step b d q' => .step b d q'.succ

/-- Run the counter unchanged; on return test whether its actual binary output contains a one. -/
def countToDecision (M : Machine) : Machine where
  states := M.states+1
  start := M.start.succ
  code := Fin.cases (scanInstruction 0) (extendInstruction M)

private theorem scan_output (M : Machine) (c : Tape) :
    ∃ d, run (countToDecision M) (c.output.length+1) ⟨0,c⟩ = some (decide (0<value c.output),d) := by
  rcases c with ⟨l,r⟩
  induction r generalizing l with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    cases x with
    | sep => exact ⟨_,rfl⟩
    | blank => exact ⟨_,rfl⟩
    | bit b =>
      cases b with
      | true =>
        have h : 0<value (true::Tape.bits xs) := by change 0<1+2*value (Tape.bits xs); omega
        refine ⟨⟨l, .bit true :: xs⟩,?_⟩
        change _ = some (decide (0<value (true :: Tape.bits xs)), _)
        rw [show decide (0<value (true::Tape.bits xs))=true from decide_eq_true h]
        rfl
      | false =>
        obtain ⟨d,hd⟩ := ih (.bit false :: l)
        have h : (0<value (false::Tape.bits xs)) ↔ (0<value (Tape.bits xs)) := by
          change (0<0+2*value (Tape.bits xs)) ↔ _; omega
        refine ⟨d,?_⟩
        change run (countToDecision M) ((Tape.bits xs).length+1)
          ⟨0, ⟨.bit false::l,xs⟩⟩ = some (decide (0<value (false::Tape.bits xs)),d)
        have he : decide (0<value (false :: Tape.bits xs)) = decide (0<value (Tape.bits xs)) := by
          by_cases hp : 0<value (Tape.bits xs)
          · simp [hp,h.mpr hp]
          · simp [hp,mt h.mp hp]
        rw [he]
        exact hd

private theorem output_after_same (c : Tape) : (c.write c.read).output=c.output := by
  rcases c with ⟨l,r⟩
  cases r with
  | nil => rfl
  | cons x xs => rfl

private theorem countToDecision_runs (M : Machine) (fuel : Nat) (c : Config M) (a : Bool) (u : Tape)
    (hr : run M fuel c = some (a,u)) :
    ∃ t d, t≤fuel+u.output.length+1 ∧ run (countToDecision M) t ⟨c.state.succ,c.tape⟩ =
      some (decide (0<value u.output),d) := by
  induction fuel generalizing c with
  | zero => simp [run] at hr
  | succ n ih =>
    cases h : M.code c.state c.tape.read with
    | halt b =>
      simp only [run,h,Option.some.injEq,Prod.mk.injEq] at hr
      rcases hr with ⟨_,rfl⟩
      obtain ⟨d,hd⟩ := scan_output M (c.tape.write c.tape.read)
      have he := output_after_same c.tape
      have hn := congrArg List.length he
      have hb := congrArg (fun w => decide (0<value w)) he
      rw [hn,hb] at hd
      refine ⟨c.tape.output.length+1+1,d,by omega,?_⟩
      rw [run]
      simp only [countToDecision, Fin.cases_succ, extendInstruction, h, Tape.move]
      exact hd
    | step b m q =>
      simp only [run,h] at hr
      obtain ⟨t,d,ht,hd⟩ := ih ⟨q,(c.tape.write b).move m⟩ hr
      refine ⟨t+1,d,by omega,?_⟩
      simpa only [run, countToDecision, Fin.cases_succ, extendInstruction, h] using hd

/-- Applies to every representation with the right numeric value, including redundant high zeroes. -/
theorem countToDecision_runInput (M : Machine) (x : Word) (t : Nat) (a : Bool) (u : Tape)
    (hr : runInput M t x = some (a,u)) :
    ∃ t' d, t'≤3*t+x.length+1 ∧ runInput (countToDecision M) t' x =
      some (decide (0<value u.output),d) := by
  obtain ⟨t',d,ht,hr'⟩ := countToDecision_runs M t (initial M x) a u hr
  have hlen := runInput_output_length_le M t x (a,u) hr
  dsimp only at hlen
  exact ⟨t',d,by omega,hr'⟩

/-- A uniform time bound for a numeric function gives a uniform decision time for positivity. -/
theorem clocked_count_positivity (count : Word → Nat) (clock : Word → Nat) (M : Machine)
    (h : ∀ x, ∃ t a u, t≤clock x ∧ runInput M t x=some (a,u) ∧ value u.output=count x) :
    ∀ x, ∃ t d, t≤3*clock x+x.length+1 ∧
      runInput (countToDecision M) t x=some (decide (0<count x),d) := by
  intro x
  obtain ⟨t,a,u,ht,hr,hu⟩ := h x
  obtain ⟨t',d,ht',hr'⟩ := countToDecision_runInput M x t a u hr
  exact ⟨t',d,by omega,hu ▸ hr'⟩

#print axioms countToDecision_runInput
#print axioms clocked_count_positivity
end ConvexUnfolding.FineGrained
