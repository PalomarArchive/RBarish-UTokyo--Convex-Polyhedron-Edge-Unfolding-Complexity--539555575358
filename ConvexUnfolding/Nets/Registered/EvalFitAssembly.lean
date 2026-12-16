module

public import ConvexUnfolding.Nets.Registered.CoverBase
public import ConvexUnfolding.Nets.Heights.RegBitsAll

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `EvalFitG`, `EvalFitC` and REG2's `AnnFit` from register coverage and register bounds

Module `ConvexUnfolding.Nets.Registered.EvalFitAssembly`.

Definitions (statement requests of the design notes §4, in their exact shapes):
* `MacroRegFactsC U c` / **`MacroRegFacts := ∃ U c, MacroRegFactsC U c`** — the requested
  `macro_reg_facts` (constant bound on every register of the macro prefix);
* `AnnFitStatementC U cJ dJ` / **`AnnFitStatement`** — the `FixedRegFacts` form of CON2
  (`ConvexUnfolding.Nets.Body.RegFinal`) for every facet of `reference H x` (fixed part and source fan);
  `SourceRegFactsC` is its source half (the `RegBitsSource`-style quantifiers), and
  `annFitStatement_of_source` assembles `AnnFitStatement` from CON2's proved `fixed_reg_facts`
  and `SourceRegFactsC`;
* `RegBitsC c d`: the body of CON's `RegBitsStatement` at fixed constants (SB's
  `regBits_statement_explicit` proves it for explicit constants, `regBitsC_explicit`);
* `RegCover o nodes`: every register is a subterm of a register of the macro environment, or a
  subterm of a circuit of `Con.facetExprs g` for some `g ∈ o.facets`; `RegCoverAll constructW H`:
  this holds for the nodes of every `CircuitsRep` of `constructW (pairWords x 1^(H x))`;
* `EvalFitA constructW budE H`: `NodesFit0` and REG2's `AnnFit` for those nodes.

Proved (no hypotheses beyond those displayed):
* `macro_closed`: every subterm of a macro register is a macro register (CON's `run_allSub`);
* **`evalFitG_of`**: `MacroRegFactsC UM cM → RegBitsC c1 d1 → KBoundG (quadW cB dB) H →
  RegCoverAll constructW H → (budget inequality) → EvalFitG constructW budE H`;
* **`evalFitA_of`**: `MacroRegFactsC UM cM → AnnFitStatementC UJ cJ dJ → RegCoverAll constructW H →
  (budget inequality) → EvalFitA constructW budE H`, and `evalFitC_of_A : EvalFitA → EvalFitC`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.AnalyticCircuit (annotate)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## Requested statements (exact shapes) -/

/-- Body of the requested `macro_reg_facts` at fixed constants. -/
def MacroRegFactsC (U c : Nat) : Prop :=
  ∀ env, SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env →
    ∀ (i : Nat) (n : Node), env[i]?=some n → Con.UB n.annotation U ∧ Con.ratBits n.annotation.jet.value≤c ∧
      Con.ratBits n.annotation.jet.slope≤c ∧
      ∀ (u : Rat) (Wd : Nat), Height Wd u → Con.ratBits (SectionC.PointwiseEvaluation.value u n.expression)≤c*(Wd+1)

/-- **The requested `macro_reg_facts`**. -/
def MacroRegFacts : Prop := ∃ U c : Nat, MacroRegFactsC U c

/-- The per-subexpression predicate of CON2's `FixedRegFacts`. -/
def RegFactsAt (U cJ dJ n : Nat) (e' : Expr) : Prop :=
  (∃ a, annotate e'=some a ∧ Con.UB a U ∧ Con.ratBits a.jet.value≤cJ*n^2+dJ ∧ Con.ratBits a.jet.slope≤cJ*n^2+dJ) ∧
    Con.ratBits (SectionC.PointwiseEvaluation.value 0 e')≤cJ*n^2+dJ

/-- `FixedRegFacts` for every facet of `reference H x` (fixed part and source fan). -/
def AnnFitStatementC (U cJ dJ : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, Con.reference H x=some o →
    ∀ g, g∈o.facets → ∀ e, e∈Con.facetExprs g →
      Con.Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ Con.UB a U ∧
          Con.ratBits a.jet.value≤cJ*(x.length+H x)^2+dJ ∧ Con.ratBits a.jet.slope≤cJ*(x.length+H x)^2+dJ) ∧
        Con.ratBits (SectionC.PointwiseEvaluation.value 0 e')≤cJ*(x.length+H x)^2+dJ) e

/-- **The requested annotation/jet analogue over `o.facets`** (`AnnFitStatement`). -/
def AnnFitStatement : Prop := ∃ U cJ dJ : Nat, AnnFitStatementC U cJ dJ

/-- The source half (quantifiers of `Con.RegBitsSource`). -/
def SourceRegFactsC (U cJ dJ : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, Con.reference H x=some o →
    ∀ g, g∈SectionC.SourceRootedFan.macroSourceFan o.environment o.compiled.target
        (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
        (SectionC.SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
          (SectionB.FiniteSchedule.compressionBits (H x))) →
      ∀ e, e∈Con.facetExprs g →
        Con.Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ Con.UB a U ∧
            Con.ratBits a.jet.value≤cJ*(x.length+H x)^2+dJ ∧ Con.ratBits a.jet.slope≤cJ*(x.length+H x)^2+dJ) ∧
          Con.ratBits (SectionC.PointwiseEvaluation.value 0 e')≤cJ*(x.length+H x)^2+dJ) e

/-- Monotonicity of the `FixedRegFacts` predicate in its constants. -/
theorem regFacts_mono {U U' cJ cJ' dJ dJ' n : Nat} (hU : U≤U') (hc : cJ≤cJ') (hd : dJ≤dJ') (e : Expr) :
    Con.Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ Con.UB a U ∧
          Con.ratBits a.jet.value≤cJ*n^2+dJ ∧ Con.ratBits a.jet.slope≤cJ*n^2+dJ) ∧
        Con.ratBits (SectionC.PointwiseEvaluation.value 0 e')≤cJ*n^2+dJ) e →
    Con.Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ Con.UB a U' ∧
          Con.ratBits a.jet.value≤cJ'*n^2+dJ' ∧ Con.ratBits a.jet.slope≤cJ'*n^2+dJ') ∧
        Con.ratBits (SectionC.PointwiseEvaluation.value 0 e')≤cJ'*n^2+dJ') e := by
  have hm : cJ*n^2+dJ≤cJ'*n^2+dJ' := Nat.add_le_add (Nat.mul_le_mul_right _ hc) hd
  refine Con.allSub_mono ?_ e
  intro e' ⟨⟨a,ha,⟨u1,u2,u3,u4⟩,h1,h2⟩,h3⟩
  have m : ∀ o : Option Nat, Con.MLe o (some U) → Con.MLe o (some U') := by
    intro o ho
    cases o with
    | none => trivial
    | some k => exact Nat.le_trans (show k≤U from ho) hU
  exact ⟨⟨a,ha,⟨m _ u1,m _ u2,m _ u3,Nat.le_trans u4 hU⟩,Nat.le_trans h1 hm,Nat.le_trans h2 hm⟩,
    Nat.le_trans h3 hm⟩

/-- `AnnFitStatement` from CON2's proved fixed part and the source half. -/
theorem annFitStatement_of_source (U cJ dJ : Nat) (hs : SourceRegFactsC U cJ dJ) :
    AnnFitStatementC (SectionI.Con.linVal SectionI.Con.tPhys.lin (SectionI.Con.Useq2 SectionI.Con.U0C
        (SectionI.Con.fixedR SectionI.Con.Xd0C SectionI.Con.XbC) 887) 0+
      SectionI.Con.Useq2 SectionI.Con.U0C (SectionI.Con.fixedR SectionI.Con.Xd0C SectionI.Con.XbC) 887+U)
      (45*Con.pB 887*432+cJ) ((45*(Con.pB 887*(3251660959858021359002+109706)+Con.qB 887)+54)+dJ) := by
  intro x src H hx o hr g hg e he
  obtain ⟨cs,hlen,_,hcyc,_,_,hsplice⟩ :=
    Con.reference_decomposition x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))) o hr
  rw [hsplice,SectionD.SourceReferenceSplice.splice_mem] at hg
  rcases hg with hs'|hf
  · exact regFacts_mono (by omega) (by omega) (by omega) e (hs x src H hx o hr g hs' e he)
  · exact regFacts_mono (by omega) (by omega) (by omega) e
      (Con.fixed_reg_facts x src H hx o hr cs hlen hcyc g (List.mem_of_mem_drop hf) e he)

/-- The body of `Con.RegBitsStatement` at fixed constants. -/
def RegBitsC (c d : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, Con.reference H x=some o →
    ∀ k : Nat, ∀ g, g∈o.facets → ∀ e, e∈Con.facetExprs g →
      Con.RegBound (c*(k+(x.length+H x)^2)+d) (Con.squeezeOf k*Con.squeezeOf k) e

/-- SB's explicit `RegBitsStatement`. -/
theorem regBitsC_explicit : RegBitsC
    ((45*Con.pB 887*(2*(7541324813229314871+1)+432)+2159394272))
    ((45*(Con.pB 887*(3251660959858021359002+109706)+Con.qB 887)+54)+30950745) :=
  SizeBounds.regBits_statement_explicit

/-! ## Coverage -/

/-- Every register is a subterm of a macro register or of a final facet circuit. -/
def RegCover (o : SectionD.BinarySourceAssembly.Output) (nodes : List Node) : Prop :=
  ∀ (i : Nat) (n : Node), nodes[i]?=some n →
    (∀ env, SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env →
      ∃ m, m∈env ∧ ESub n.expression m.expression) ∨
    (∃ g, g∈o.facets ∧ ∃ e, e∈Con.facetExprs g ∧ ESub n.expression e)

/-- Coverage for every circuit-body representation produced by `constructW` on valid words. -/
def RegCoverAll (constructW : W → W) (H : W → Nat) : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ o, Con.reference H x=some o → ∀ nodes : List Node,
    CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets → RegCover o nodes

/-- The size obligation for REG2's `certW`/`cpcvW` (`NodesFit0` and `AnnFit`). -/
def EvalFitA (constructW budE : W → W) (H : W → Nat) : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ o, Con.reference H x=some o → ∀ nodes : List Node,
    CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets →
    NodesFit0 (budE (pairWords x (List.replicate (H x) true))) nodes ∧
      Reg2.AnnFit (budE (pairWords x (List.replicate (H x) true))) nodes

theorem evalFitC_of_A {constructW budE : W → W} {H : W → Nat} (h : EvalFitA constructW budE H) :
    EvalFitC constructW budE H := by
  intro x src hx o ho nodes hc
  obtain ⟨h1,h2⟩ := h x src hx o ho nodes hc
  exact ⟨h1,jetsFit_of_annFit h2⟩

/-! ## Macro closure -/

/-- Every subterm of a macro register is (the expression of) a macro register. -/
theorem macro_closed {env : List Node}
    (henv : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env) {m : Node}
    (hm : m∈env) {a : Expr} (ha : ESub a m.expression) : ∃ m', m'∈env ∧ m'.expression=a := by
  have h := Con.run_allSub (fun a => ∃ m', m'∈env ∧ m'.expression=a) _ [] env henv (by simp)
    (fun n hn => ⟨n,hn,rfl⟩) m hm
  exact allSub_esub h ha

theorem circuitsRep_correct {w : W} {nodes : List Node} {fs : List SectionC.LiteralStellarBirth.EFacet}
    (h : CircuitsRep w nodes fs) : ∀ n, n∈nodes → n.Correct := by
  obtain ⟨p,_,_,_,_,hr,_⟩ := h
  exact run_mem_correct hr

/-- A register covered by the macro environment inherits the macro facts. -/
theorem macro_facts_of_cover {U c : Nat} (hM : MacroRegFactsC U c) {n : Node} (hn : n.Correct)
    (env : List Node) (henv : SectionC.CircuitProgram.run [] SectionC.MacroCircuitData.program=some env)
    {m : Node} (hm : m∈env) (hs : ESub n.expression m.expression) :
    Con.UB n.annotation U ∧ Con.ratBits n.annotation.jet.value≤c ∧ Con.ratBits n.annotation.jet.slope≤c ∧
      ∀ (u : Rat) (Wd : Nat), Height Wd u → Con.ratBits (SectionC.PointwiseEvaluation.value u n.expression)≤c*(Wd+1) := by
  obtain ⟨m',hm',he⟩ := macro_closed henv hm hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm'
  have hc' : m'.Correct := run_mem_correct henv m' hm'
  have ea : n.annotation=m'.annotation := by
    have h1 : annotate n.expression=some n.annotation := hn
    have h2 : annotate m'.expression=some m'.annotation := hc'
    rw [he] at h2
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨f1,f2,f3,f4⟩ := hM env henv j m' hj
  rw [ea,← he]
  exact ⟨f1,f2,f3,f4⟩

/-! ## Arithmetic -/

theorem height_squeeze (k : Nat) : Height (2*k) (Con.squeezeOf k*Con.squeezeOf k) := by
  have hs : Height k (Con.squeezeOf k) := by
    have := height_div height_one (Con.power_height k); simpa [Con.squeezeOf] using this
  have := height_mul hs hs; rw [show 2*k=k+k by omega]; exact this

theorem height_squeeze1 (k : Nat) : Height k (Con.squeezeOf k) := by
  have := height_div height_one (Con.power_height k); simpa [Con.squeezeOf] using this

theorem lin_quad (c d cB dB k n2 a2 : Nat) (hk : k≤cB*a2+dB) (hn : n2≤a2) :
    c*(k+n2)+d≤c*(cB+1)*a2+(c*dB+d) := by
  have h1 : c*(k+n2)≤c*(cB*a2+dB+a2) := Nat.mul_le_mul_left c (by omega)
  have e : c*(cB*a2+dB+a2)=c*(cB+1)*a2+c*dB := by grind
  omega

theorem input_len (x : W) (h : Nat) : x.length+h≤(pairWords x (List.replicate h true)).length := by
  rw [pairWords_length,List.length_replicate]; omega

theorem sq_le {a b : Nat} (h : a≤b) : a^2≤b*b := by rw [Nat.pow_two]; exact Nat.mul_le_mul h h

/-! ## `EvalFitG` -/

/-- **`EvalFitG` from coverage, the macro facts, `RegBitsC` and `KBoundG`.** -/
theorem evalFitG_of (constructW budE : W → W) (H : W → Nat) (UM cM c1 d1 cB dB : Nat)
    (hM : MacroRegFactsC UM cM) (hR : RegBitsC c1 d1) (hK : KBoundG (quadW cB dB) H)
    (hcov : RegCoverAll constructW H)
    (hE : ∀ a : W, 2*((c1*(cB+1)+2*cM*cB+cB)*(a.length*a.length)+(c1*dB+d1+cM*(2*dB+1)+dB+1))≤(budE a).length) :
    EvalFitG constructW budE H := by
  intro x src hx o ho nodes hc
  have hcov' := hcov x src hx o ho nodes hc
  have hcor := circuitsRep_correct hc
  obtain ⟨hkeq,_⟩ := Con.physicalBody_spec H x src hx o ho
  have hk := hK x src hx o ho
  rw [← hkeq,quadW_spec,List.length_replicate] at hk
  generalize ha : pairWords x (List.replicate (H x) true)=a at hk ⊢
  have hn : x.length+H x≤a.length := by rw [← ha]; exact input_len x (H x)
  generalize hkk : (Con.schedule H x).k=k at hk ⊢
  have hE' := hE a
  have hn2 : (x.length+H x)^2≤a.length*a.length := sq_le hn
  generalize a.length*a.length=a2 at hk hE' hn2
  constructor
  · have h1 := ratSize_le (Con.squeezeOf k)
    have h2 := Con.ratBits_of_height _ _ (height_squeeze1 k)
    have e : (c1*(cB+1)+2*cM*cB+cB)*a2=c1*(cB+1)*a2+2*cM*cB*a2+cB*a2 := by grind
    omega
  · intro i n hi
    have hnc : n.Correct := hcor n (List.mem_of_getElem? hi)
    have hb : Con.ratBits (SectionC.PointwiseEvaluation.value (Con.squeezeOf k*Con.squeezeOf k) n.expression)≤
        (c1*(cB+1)+2*cM*cB+cB)*a2+(c1*dB+d1+cM*(2*dB+1)+dB+1) := by
      rcases hcov' i n hi with hm|⟨g,hg,e,he,hs⟩
      · obtain ⟨p,_,_,_,_,henv,_⟩ := Con.construct_spec x src hx 0 0
        obtain ⟨m,hm,hs⟩ := hm _ henv
        have f := (macro_facts_of_cover hM hnc _ henv hm hs).2.2.2 _ _ (height_squeeze k)
        have e1 : cM*(2*k+1)≤cM*(2*(cB*a2+dB)+1) := Nat.mul_le_mul_left cM (by omega)
        have e2 : cM*(2*(cB*a2+dB)+1)=2*cM*cB*a2+cM*(2*dB+1) := by grind
        have e3 : (c1*(cB+1)+2*cM*cB+cB)*a2=c1*(cB+1)*a2+2*cM*cB*a2+cB*a2 := by grind
        omega
      · have f := allSub_esub (hR x src H hx o ho k g hg e he) hs
        have f2 := lin_quad c1 d1 cB dB k _ a2 hk hn2
        have e3 : (c1*(cB+1)+2*cM*cB+cB)*a2=c1*(cB+1)*a2+2*cM*cB*a2+cB*a2 := by grind
        omega
    have h1 := ratSize_le (SectionC.PointwiseEvaluation.value (Con.squeezeOf k*Con.squeezeOf k) n.expression)
    omega

/-! ## `EvalFitA` (hence `EvalFitC`) -/

/-- **`NodesFit0` and `AnnFit` from coverage, the macro facts and `AnnFitStatementC`.** -/
theorem evalFitA_of (constructW budE : W → W) (H : W → Nat) (UM cM UJ cJ dJ : Nat)
    (hM : MacroRegFactsC UM cM) (hJ : AnnFitStatementC UJ cJ dJ) (hcov : RegCoverAll constructW H)
    (hE : ∀ a : W, 4*cJ*(a.length*a.length)+(4*dJ+4*cM+4*UM+4*UJ+3)≤(budE a).length) :
    EvalFitA constructW budE H := by
  intro x src hx o ho nodes hc
  have hcov' := hcov x src hx o ho nodes hc
  have hcor := circuitsRep_correct hc
  generalize ha : pairWords x (List.replicate (H x) true)=a
  have hn : x.length+H x≤a.length := by rw [← ha]; exact input_len x (H x)
  have hn2 : (x.length+H x)^2≤a.length*a.length := sq_le hn
  have hE' := hE a
  generalize a.length*a.length=a2 at hE' hn2
  have key : ∀ (i : Nat) (n : Node), nodes[i]?=some n →
      Reg2.annSize n.annotation≤4*cJ*a2+(4*dJ+4*cM+4*UM+4*UJ+3) ∧
        2*Con.ratBits (SectionC.PointwiseEvaluation.value 0 n.expression)≤4*cJ*a2+(4*dJ+4*cM+4*UM+4*UJ+3) := by
    intro i n hi
    have hnc : n.Correct := hcor n (List.mem_of_getElem? hi)
    have e1 : cJ*(x.length+H x)^2≤cJ*a2 := Nat.mul_le_mul_left cJ hn2
    rcases hcov' i n hi with hm|⟨g,hg,e,he,hs⟩
    · obtain ⟨p,_,_,_,_,henv,_⟩ := Con.construct_spec x src hx 0 0
      obtain ⟨m,hm,hs⟩ := hm _ henv
      obtain ⟨f1,f2,f3,f4⟩ := macro_facts_of_cover hM hnc _ henv hm hs
      have f5 := f4 0 0 height_zero
      simp only [Nat.zero_add,Nat.mul_one] at f5
      have f6 := annSize_le n.annotation UM f1
      have e2 : 4*cJ*a2=4*(cJ*a2) := by grind
      omega
    · have f := allSub_esub (hJ x src H hx o ho g hg e he) hs
      obtain ⟨⟨a',ha',hu,hv,hs'⟩,h0⟩ := f
      have ea : a'=n.annotation := by
        have h1 : annotate n.expression=some n.annotation := hnc
        exact Option.some.inj (ha'.symm.trans h1)
      subst ea
      have f6 := annSize_le n.annotation UJ hu
      have e2 : 4*cJ*a2=4*(cJ*a2) := by grind
      omega
  refine ⟨?_,?_⟩
  · intro i n hi
    have h1 := ratSize_le (SectionC.PointwiseEvaluation.value 0 n.expression)
    have := (key i n hi).2
    show _≤(budE a).length
    omega
  · intro i n hi
    exact Nat.le_trans (key i n hi).1 hE'

end ConvexUnfolding.SectionI.Reg
