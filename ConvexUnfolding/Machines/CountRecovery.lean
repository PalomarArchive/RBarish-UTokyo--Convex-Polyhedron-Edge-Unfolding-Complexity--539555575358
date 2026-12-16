module

public import ConvexUnfolding.Bounds.QuerySemantics

/-! An exact counter for either target yields a counter for the source.
All transducers below run on existing finite machines. A disjoint stack saves
the original source word through query construction and the target computation. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity TargetRuntime.BinaryArithmetic SectionI
open Complexity.StackProgram Complexity.StackWords
open CNSVerifier (pull liftProgram lift_exec)
open Complexity.StackMachine (Registers set)

/-- A fixed single-tape machine returns a canonical binary count within a
word-dependent clock. -/
def CountsWithin (M : Machine) (f T : Word → Nat) : Prop :=
  ∀ x, ∃ t tape, t ≤ T x ∧ runInput M t x = some (true,tape) ∧
    Canonical tape.output ∧ value tape.output = f x

private theorem sum_le_pow (n : Nat) (f : Word → Nat) (h : ∀ w, f w ≤ 1) :
    CountingBridge.sumWords n f ≤ 2^n := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    rw [CountingBridge.sumWords, Nat.pow_succ]
    have h₀ := ih (fun w => f (false::w)) (fun w => h _)
    have h₁ := ih (fun w => f (true::w)) (fun w => h _)
    omega

theorem canonical_target_answer_length (v : Variant) (q a : Word)
    (hc : Canonical a) (ha : value a = targetCount v q) : a.length ≤ 3*q.length+1 := by
  apply canonical_length_of_value_lt _ _ hc
  rw [ha,Nat.pow_succ]
  have hh (chk : Word → Bool) : CountingBridge.countWords (3*q.length) chk ≤ 2^(3*q.length) := by
    apply sum_le_pow
    intro w
    split <;> decide
  have h : targetCount v q ≤ 2^(3*q.length) := by
    cases v with
    | weak => rw [targetCount, ← BinaryTarget.padded_count_eq]; apply hh
    | strong => rw [targetCount, ← Strong.StrongTarget.padded_count_eq]; apply hh
  have := Nat.two_pow_pos (3*q.length)
  omega

namespace RecoveryPipeline

private def inner (Q A : Machine) :=
  seq (copy (0:Fin 7) 1 2)
    (seq (liftProgram FactorPair.simulatorSlot (TapeToStacks.normalized Q))
      (FactorPair.program A))

private def innerEncoding (Q A : Machine) :=
  copyMapEncoding.sum ((TapeToStacks.normalEncoding Q).sum (FactorPair.encoding A))

private theorem inner_runs (Q A : Machine) (x : Word) (tq ta : Nat) (q a : Tape)
    (hq : runInput Q tq x = some (true,q)) (ha : runInput A ta q.output = some (true,a)) :
    ∃ t out, t ≤ 34*x.length + 18*tq + 18*q.output.length + 18*ta + 11*a.output.length + 106 ∧
      Exec (inner Q A) (inner Q A).start (StackPair.initial x) t (true,out) ∧
      out 0 = pairWords x a.output := by
  let r := StackPair.initial x
  have hc := exec_copy (0:Fin 7) 1 2 (by decide) (by decide) (by decide) r
    (by simp [r,StackPair.initial,StackPair.input])
  have hm : set r (1:Fin 7) x = StackPair.unpacked x x := by
    funext j
    by_cases h0 : j=0
    · subst j; simp [r,StackPair.initial,StackPair.unpacked,StackPair.input]
    · by_cases h1 : j=1
      · subst j; simp [r,StackPair.unpacked,StackPair.input,StackPair.certificate]
      · simp [r,StackMachine.set,StackPair.initial,StackPair.unpacked,StackPair.input,
          StackPair.certificate,h0,h1]
  have hc' : Exec (copy (0:Fin 7) 1 2) (.inl false) r (5*x.length+6) (true, StackPair.unpacked x x) := by
    simpa [r,StackPair.initial,StackPair.input,hm] using hc
  obtain ⟨t₁,h₁,e₁⟩ := FactorPair.simulate_runs Q tq x x q hq
  obtain ⟨t₂,h₂,e₂⟩ := FactorPair.simulate_runs A ta q.output x a ha
  obtain ⟨out,ef,ho⟩ := FactorPair.finish_runs a.output x
  exact ⟨5*x.length+6+(t₁+(t₂+(11*a.output.length+11*x.length+28))),out,by omega,exec_seq _ _ hc' (exec_seq _ _ e₁ (exec_seq _ _ e₂ ef)),ho⟩

private def innerSlot (i : Fin 7) : Fin 9 := ⟨i.val, by omega⟩
private def postSlot (i : Fin 3) : Fin 9 := if i=0 then 0 else if i=1 then 7 else 8

private def program (Q A R : Machine) :=
  seq (liftProgram innerSlot (inner Q A)) (liftProgram postSlot (TapeToStacks.normalized R))

private def encoding (Q A R : Machine) := (innerEncoding Q A).sum (TapeToStacks.normalEncoding R)

private def stack (Q A R : Machine) := StackProgram.compile (program Q A R) (encoding Q A R)

private theorem stack_runs (Q A R : Machine) (x : Word) (tq ta tr : Nat) (q a res : Tape)
    (hq : runInput Q tq x = some (true,q)) (ha : runInput A ta q.output = some (true,a))
    (hr : runInput R tr (pairWords x a.output) = some (true,res)) :
    ∃ t out, t ≤ 34*x.length + 18*tq + 18*q.output.length + 18*ta + 11*a.output.length +
        106 + 18*((pairWords x a.output).length+tr+2) ∧
      StackMachine.runInput (stack Q A R) t x = some (true,out) ∧ out 0 = res.output := by
  let init : Registers 8 := fun i => if i=0 then x else []
  have hi : pull innerSlot init = StackPair.initial x := by
    funext i
    change (if innerSlot i=0 then x else []) = (if i=0 then x else [])
    have eq : innerSlot i = 0 ↔ i=0 := by
      change ((⟨i.val,_⟩ : Fin 9)=0) ↔ i=0
      exact ⟨fun h => Fin.ext (congrArg (Fin.val (n:=9)) h), fun h => Fin.ext (congrArg (Fin.val (n:=7)) h)⟩
    simp only [eq]
  obtain ⟨t₁,b,h₁,e₁,hb⟩ := inner_runs Q A x tq ta q a hq ha
  obtain ⟨mid,em,hm,hf⟩ := lift_exec innerSlot (by intro i j h; exact Fin.ext (congrArg (Fin.val (n:=9)) h)) e₁ init hi
  have h0 : mid 0 = pairWords x a.output := (congrFun hm 0).trans hb
  have h7 : mid 7 = [] := hf 7 (by decide +kernel)
  have h8 : mid 8 = [] := hf 8 (by decide +kernel)
  have hp : pull postSlot mid = TapeToStacks.regs (pairWords x a.output) [] [] := by
    funext i
    rcases (by decide +kernel : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
    · exact h0
    · exact h7
    · exact h8
  obtain ⟨t₂,h₂,e₂⟩ := TapeToStacks.exec_normalized R tr _ _ hr
  obtain ⟨out,eo,ho,_⟩ := lift_exec postSlot (by change ∀ i j : Fin 3, postSlot i = postSlot j → i=j; decide +kernel) e₂ mid hp
  have hall := exec_seq _ _ em eo
  exact ⟨_,out,Nat.add_le_add h₁ h₂,compile_exec (encoding Q A R) hall,congrFun ho 0⟩

/-- The registered stack program pays 18 stack steps per oracle-machine step
and an additive polynomial in the original input length. -/
theorem exact_stack (v : Variant) (M : Machine) (T : Word → Nat)
    (hM : CountsWithin M (targetCount v) T) :
    ∃ (S : StackMachine.Machine) (c k : Nat), ∀ x : Word, ∃ t out,
      t ≤ powerBound c k x.length + 18*T (geometricQuery x) ∧
      StackMachine.runInput S t x = some (true,out) ∧
      Canonical (out 0) ∧ value (out 0) = BinarySource.count x := by
  obtain ⟨Q,cq,kq,hQ⟩ := geometricQuery_polyTime
  obtain ⟨R,cr,kr,hR⟩ := MachineCounting.recoverWord_polyTime _ (geometricFactor_polyTime v)
  obtain ⟨cq',kq',hsize⟩ := polyTime_output_length geometricQuery_polyTime
  let qlen := powerBound cq' kq'
  let alen := fun n => 3*qlen n + 1
  let plen := fun n => 2*n + alen n + 1
  have hpq : PolynomialBound qlen := PolynomialBound.power _ _
  have hpa : PolynomialBound alen := ((PolynomialBound.constant 3).mul hpq).add
    (PolynomialBound.constant 1)
  have hpp : PolynomialBound plen := (((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    hpa).add (PolynomialBound.constant 1)
  let overhead := fun n => 34*n + 18*powerBound cq kq n + 18*qlen n + 11*alen n + 106 +
    18*(plen n + powerBound cr kr (plen n) + 2)
  have hpoly : PolynomialBound overhead := by
    exact ((((((PolynomialBound.constant 34).mul PolynomialBound.identity).add
      ((PolynomialBound.constant 18).mul (PolynomialBound.power cq kq))).add
      ((PolynomialBound.constant 18).mul hpq)).add ((PolynomialBound.constant 11).mul hpa)).add
      (PolynomialBound.constant 106)).add ((PolynomialBound.constant 18).mul
      ((hpp.add ((PolynomialBound.power cr kr).comp hpp)).add (PolynomialBound.constant 2)))
  obtain ⟨c,k,hpoly⟩ := hpoly
  refine ⟨stack Q M R,c,k,fun x => ?_⟩
  obtain ⟨tq,q,htq,hq,hqo⟩ := hQ x
  obtain ⟨ta,a,hta,ha,hc,hav⟩ := hM (geometricQuery x)
  obtain ⟨tr,res,htr,hr,hro⟩ := hR (pairWords x a.output)
  obtain ⟨t,out,ht,he,ho⟩ := stack_runs Q M R x tq ta tr q a res hq (hqo ▸ ha) hr
  have hql : q.output.length ≤ qlen x.length := hqo ▸ hsize x
  have hal := canonical_target_answer_length v (geometricQuery x) a.output hc hav
  have hal' : a.output.length ≤ alen x.length := by
    unfold alen
    have hs := hsize x
    change (geometricQuery x).length ≤ qlen x.length at hs
    omega
  have hpl : (pairWords x a.output).length ≤ plen x.length := by
    simp [pairWords,plen]
    omega
  have htr' := Nat.le_trans htr (powerBound_mono cr kr hpl)
  have hb := hpoly x.length
  change overhead x.length ≤ powerBound c k x.length at hb
  dsimp only [overhead] at hb
  have hc' := recover_named_count v x a.output hav
  exact ⟨t,out,by omega,he,ho ▸ hro ▸ hc'.1,ho ▸ hro ▸ hc'.2⟩

/-- Running the same computation on the project's single-tape model incurs
the existing compiler's explicit simulation budget. -/
theorem exact_tape (v : Variant) (M : Machine) (T : Word → Nat)
    (hM : CountsWithin M (targetCount v) T) :
    ∃ (S : StackMachine.Machine) (c k : Nat), CountsWithin (StackCompile.compile S) BinarySource.count
      (fun x => StackCompile.budget S x.length (powerBound c k x.length + 18*T (geometricQuery x))) := by
  obtain ⟨S,c,k,hS⟩ := exact_stack v M T hM
  refine ⟨S,c,k,fun x => ?_⟩
  obtain ⟨t,out,ht,he,hc,hv⟩ := hS x
  obtain ⟨s,tape,hs,hp,hw⟩ := StackCompile.simulate S t x (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono S x.length ht),hp,hw ▸ hc,hw ▸ hv⟩

private theorem compiler_square (S : StackMachine.Machine) (n u : Nat) :
    StackCompile.budget S n u ≤ (2*S.stacks+11 + (4*(S.stacks+1)+17))*(n+u+1)^2 := by
  let D := n+u+1
  have hd : D ≥ 1 := by dsimp [D]; omega
  have cn (c : Nat) : c ≤ c*D := by simpa using Nat.mul_le_mul_left c hd
  have hn : n ≤ D := by dsimp [D]; omega
  have hu : u ≤ D := by dsimp [D]; omega
  have hs : D ≤ D^2 := by simpa [Nat.pow_two] using cn D
  have hinit : StackInit.initBudget S.stacks n ≤ (2*S.stacks+11)*D := by
    unfold StackInit.initBudget
    have hy := cn (2*S.stacks+9)
    have hw := Nat.mul_le_mul_left 2 hn
    rw [show 2*S.stacks+11=2+(2*S.stacks+9) by omega, Nat.add_mul]
    omega
  have hins : StackSimulation.instructionBudget S (n+u) ≤ (4*(S.stacks+1)+17)*D := by
    unfold StackSimulation.instructionBudget
    change 4*((S.stacks+1)*D+1)+13 ≤ _
    rw [Nat.mul_add 4, Nat.add_mul (4*(S.stacks+1)) 17, Nat.mul_assoc]
    have hz := cn 17
    omega
  unfold StackCompile.budget
  rw [Nat.add_mul]
  apply Nat.add_le_add (Nat.le_trans hinit (Nat.mul_le_mul_left _ hs))
  calc
    _ ≤ D*((4*(S.stacks+1)+17)*D) := Nat.mul_le_mul hu hins
    _ = _ := by rw [Nat.pow_two]; ac_rfl

private theorem square_sum (a b : Nat) : (a+b)^2 ≤ 4*(a^2+b^2) := by
  by_cases h : a ≤ b
  · calc
      _ ≤ (2*b)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*b^2 := by rw [Nat.mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc
      _ ≤ (2*a)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*a^2 := by rw [Nat.mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The single-tape counter has an additive source polynomial and a
uniform constant times the square of the target counter's clock. -/
theorem exact_tape_quadratic (v : Variant) (M : Machine) (T : Word → Nat)
    (hM : CountsWithin M (targetCount v) T) :
    ∃ (R : Machine) (c k C : Nat), CountsWithin R BinarySource.count
      (fun x => powerBound c k x.length + C * (T (geometricQuery x))^2) := by
  obtain ⟨S,c,k,h⟩ := exact_tape v M T hM
  let K := 2*S.stacks+11+(4*(S.stacks+1)+17)
  have poly := (PolynomialBound.constant (K*4)).mul
    (((PolynomialBound.identity.add (PolynomialBound.power c k)).add
      (PolynomialBound.constant 1)).pow 2)
  obtain ⟨c',k',hpoly⟩ := poly
  refine ⟨StackCompile.compile S,c',k',K*4*18^2,fun x => ?_⟩
  obtain ⟨t,tape,ht,hr,hc,hv⟩ := h x
  let a := x.length+powerBound c k x.length+1
  let b := 18*T (geometricQuery x)
  have hbound := Nat.le_trans ht (compiler_square S _ _)
  change t ≤ K*(x.length+(powerBound c k x.length + b)+1)^2 at hbound
  rw [show x.length+(powerBound c k x.length+b)+1=a+b by dsimp [a]; omega] at hbound
  have hf := Nat.le_trans hbound (Nat.mul_le_mul_left K (square_sum a b))
  have heq : K*(4*(a^2+b^2))=K*4*a^2+K*4*18^2*(T (geometricQuery x))^2 := by
    simp only [b,Nat.mul_pow,Nat.mul_add]
    ac_rfl
  rw [heq] at hf
  have hp : K*4*a^2 ≤ powerBound c' k' x.length := hpoly x.length
  exact ⟨t,tape,Nat.le_trans hf (Nat.add_le_add_right hp _),hr,hc,hv⟩

end RecoveryPipeline
#print axioms RecoveryPipeline.exact_tape_quadratic
end ConvexUnfolding.FineGrained
