module

public import ConvexUnfolding.Nets.Heights.RegBitsAll

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Register facts for every facet of `reference H x`: explicit `RegBitsStatement` and `AnnFitStatement`

Module `ConvexUnfolding.Nets.Body.RegFactsAll`, namespace
`ConvexUnfolding.SectionI.Con`. Requested by REG (the design notes §4, "To CON2 / SBR").
Here `n = |x| + H x`, and "register" means every subexpression (`Expr.AllSub`) of every circuit of
`facetExprs g` (12 coordinates and `physicalArea g`) of every facet `g ∈ o.facets`, `reference H x = some o`.

**Proved (no hypotheses):**
* `RegBitsAt c d` is the body of `RegBitsStatement` (`ConvexUnfolding.Nets.Body.RegisterBounds`) at fixed `c d`;
  `regBits_at : RegBitsAt cR dR` with
  `cR = 45·pB 887·(2·(7541324813229314871+1)+432) + 2159394272`,
  `dR = (45·(pB 887·(3251660959858021359002+109706) + qB 887)+54) + 30950745`
  (this is SBR's `SizeBounds.regBits_statement_explicit`, which combines CON2's `regBits_fixed_explicit` and SBR's
  `source_reg_bits : RegBitsSource 2159394272 30950745`); `regBitsStatement_of_at`, `regBits_statement_con`.
* `annotate_allSub`: a successful `annotate` succeeds on every subexpression.
* `facet_annotate`: `checkBody fs = some cert`, `g ∈ fs` ⇒ every circuit of `facetExprs g` has an annotation.
* `source_reg_facts`: for every facet of the source fan, every register `e'` has `annotate e' = some a` with
  `UB a K`, `ratBits` of the jet value and slope `≤ K+1`, and `ratBits (value 0 e') ≤ K+1`,
  `K = 17040000000·n² + 244300000` (from SB's `source_register_bound` and `checkBody`).
* `AnnFitAt cU dU cJ dJ`: the `FixedRegFacts` form for **all** of `o.facets`, with the annotation bound
  `cU·n² + dU` in place of a constant; **`ann_fit_at : AnnFitAt 17040000000 (UfinC + 244300000) cJ dJ`** with
  `UfinC = linVal tPhys.lin (Useq2 U0C (fixedR Xd0C XbC) 887) 0 + Useq2 U0C (fixedR Xd0C XbC) 887` (CON2's fixed bound,
  written unfolded), `cJ = 45·pB 887·432 + 17040000000`,
  `dJ = (45·(pB 887·(3251660959858021359002+109706) + qB 887)+54) + 244300000 + 1`; `ann_fit : AnnFitStatement`.

**Difference to the request.** the design notes asks for "the `fixed_reg_facts` form for the source fan as
well", whose annotation bound `U` is a constant. For the source fan no input-independent `U` is available:
the annotation domains and majorant exponents of source circuits are bounded only by SB's quadratic
`17040000000·n² + 244300000` (and the source certificate domains genuinely grow with `L` and the gradients,
ANALYTIC_AND_AREA §4.3: `2hd + hA + 48 ≤ L + 3LT + LN + 680`), so the constant form is not provable from the
available results and is expected to be false. `AnnFitAt` therefore bounds `UB` by `cU·n² + dU`, which is all a
polynomial `annSize` budget needs. The jet and value-at-0 bounds have exactly the requested `cJ·n² + dJ` form.

The big constants `pB 887`, `qB 887`, `Useq2 … 887` are never evaluated; arithmetic is done in lemmas over
variables (`arith_*`) that are only instantiated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.LiteralBodyCertificate ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice_mem)
open ConvexUnfolding.SectionC.SourceRootedFan (macroSourceFan)
open ConvexUnfolding.SectionC.SourceFinitePrecision (initialBits)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.PointwiseEvaluation (value)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## `RegBitsStatement` with explicit constants -/

/-- The body of `RegBitsStatement` at fixed constants `c d`. -/
def RegBitsAt (c d : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ k : Nat, ∀ g, g∈o.facets → ∀ e, e∈facetExprs g →
      RegBound (c*(k+(x.length+H x)^2)+d) (squeezeOf k*squeezeOf k) e

theorem regBitsStatement_of_at {c d : Nat} (h : RegBitsAt c d) : RegBitsStatement := ⟨c,d,h⟩

/-- **`RegBitsStatement`, explicit numerals** (SBR's `regBits_statement_explicit`, restated). -/
theorem regBits_at : RegBitsAt (45*pB 887*(2*(7541324813229314871+1)+432)+2159394272)
    ((45*(pB 887*(3251660959858021359002+109706)+qB 887)+54)+30950745) :=
  SizeBounds.regBits_statement_explicit

theorem regBits_statement_con : RegBitsStatement := regBitsStatement_of_at regBits_at

/-! ## Existence of annotations of every register -/

/-- A successful annotation succeeds on every subexpression. -/
theorem annotate_allSub : ∀ (e : Expr) (a : Annotation), annotate e=some a →
    Expr.AllSub (fun e' => ∃ b, annotate e'=some b) e
  | .const _, a, h => ⟨a,h⟩
  | .param, a, h => ⟨a,h⟩
  | .neg x, a, h => by
    refine ⟨⟨a,h⟩,?_⟩
    cases hx : annotate x with
    | none => simp [annotate,hx] at h
    | some b => exact annotate_allSub x b hx
  | .add x y, a, h => by
    refine ⟨⟨a,h⟩,?_,?_⟩
    · cases hx : annotate x with
      | none => simp [annotate,hx] at h
      | some b => exact annotate_allSub x b hx
    · cases hy : annotate y with
      | none => simp [annotate,hy] at h
      | some b => exact annotate_allSub y b hy
  | .mul x y, a, h => by
    refine ⟨⟨a,h⟩,?_,?_⟩
    · cases hx : annotate x with
      | none => simp [annotate,hx] at h
      | some b => exact annotate_allSub x b hx
    · cases hy : annotate y with
      | none => simp [annotate,hy] at h
      | some b => exact annotate_allSub y b hy
  | .inv x, a, h => by
    refine ⟨⟨a,h⟩,?_⟩
    cases hx : annotate x with
    | none => simp [annotate,hx] at h
    | some b => exact annotate_allSub x b hx

theorem coordRec_mem (p : E3) (e : Expr) (he : e∈[p.x,p.y,p.z]) : coordinateRecord e∈pointCoordinates p := by
  show coordinateRecord e∈[coordinateRecord p.x,coordinateRecord p.y,coordinateRecord p.z]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
  rcases he with rfl|rfl|rfl <;> simp

/-- Every circuit of every facet of a certified body has an annotation. -/
theorem facet_annotate (fs : List EFacet) (cert : Certificate) (hc : checkBody fs=some cert)
    (g : EFacet) (hg : g∈fs) : ∀ e, e∈facetExprs g → ∃ a, annotate e=some a := by
  unfold checkBody at hc
  obtain ⟨cc,hcc,hrest⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨nd,hnd,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨sd,hsd,_⟩ := Option.bind_eq_some_iff.mp hrest
  have hco : ∀ e, coordinateRecord e∈pointCoordinates g.p0++pointCoordinates g.p1++pointCoordinates g.p2 →
      ∃ a, annotate e=some a := by
    intro e hm
    obtain ⟨a,ha,_⟩ := checkCoordinates_entries _ cc hcc (coordinateRecord e) (List.mem_flatMap.mpr ⟨g,hg,hm⟩)
    exact ⟨a,ha⟩
  have hno : ∀ e, e∈[g.normal.x,g.normal.y,g.normal.z] → ∃ a, annotate e=some a := by
    intro e hm
    obtain ⟨a,ha,_⟩ := checkDomains_entries _ nd hnd e (List.mem_flatMap.mpr ⟨g,hg,hm⟩)
    exact ⟨a,ha⟩
  have hsi : ∃ a, annotate (physicalArea g)=some a := by
    have hm : (⟨physicalArea g,true⟩ : SignCondition)∈signs fs :=
      List.mem_flatMap.mpr ⟨g,hg,List.mem_cons_self⟩
    obtain ⟨a,ha,_⟩ := checkSigns_entries _ sd hsd _ hm
    exact ⟨a,ha⟩
  intro e he
  have he' : e∈[g.p0.x,g.p0.y,g.p0.z,g.p1.x,g.p1.y,g.p1.z,g.p2.x,g.p2.y,g.p2.z,
      g.normal.x,g.normal.y,g.normal.z,physicalArea g] := he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
  rcases he' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hco _ (List.mem_append_left _ (List.mem_append_left _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_left _ (List.mem_append_left _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_left _ (List.mem_append_left _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_left _ (List.mem_append_right _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_left _ (List.mem_append_right _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_left _ (List.mem_append_right _ (coordRec_mem _ _ (by simp))))
  · exact hco _ (List.mem_append_right _ (coordRec_mem _ _ (by simp)))
  · exact hco _ (List.mem_append_right _ (coordRec_mem _ _ (by simp)))
  · exact hco _ (List.mem_append_right _ (coordRec_mem _ _ (by simp)))
  · exact hno _ (by simp)
  · exact hno _ (by simp)
  · exact hno _ (by simp)
  · exact hsi

/-- The registers of every facet of `reference H x` have annotations. -/
theorem reference_annotate (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (H : W → Nat) (o : SectionD.BinarySourceAssembly.Output) (hr : reference H x=some o) :
    ∀ g, g∈o.facets → ∀ e, e∈facetExprs g → Expr.AllSub (fun e' => ∃ b, annotate e'=some b) e := by
  intro g hg e he
  obtain ⟨o',hr',_,_,_,_,hcb,_⟩ := reference_spec H x src hx
  have ho : o'=o := Option.some.inj (hr'.symm.trans hr)
  subst ho
  obtain ⟨a,ha⟩ := facet_annotate _ _ hcb g hg e he
  exact annotate_allSub e a ha

/-! ## Source fan -/

theorem ub_of_annBound (K : Nat) (a : Annotation) (h : SizeBounds.AnnBound K a) : UB a K := by
  have hm : ∀ x : Option Nat, SizeBounds.MB x K → MLe x (some K) := by
    intro x hx
    cases x with
    | none => trivial
    | some k => exact hx k rfl
  exact ⟨hm _ h.2.2.1,hm _ h.2.2.2.1,hm _ h.2.2.2.2.1,h.2.2.2.2.2⟩

/-- **Annotation, jet and value-at-0 facts for every register of the source fan.** -/
theorem source_reg_facts (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (H : W → Nat) (o : SectionD.BinarySourceAssembly.Output) (hr : reference H x=some o) :
    ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) →
      ∀ e, e∈facetExprs g → (∀ e', e'∈facetExprs g → ∃ a, annotate e'=some a) →
      Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ UB a (17040000000*(x.length+H x)^2+244300000) ∧
          ratBits a.jet.value≤17040000000*(x.length+H x)^2+244300000+1 ∧
          ratBits a.jet.slope≤17040000000*(x.length+H x)^2+244300000+1) ∧
        ratBits (value 0 e')≤17040000000*(x.length+H x)^2+244300000+1) e := by
  intro g hg e he hex
  have hB := SizeBounds.allSub_of_subs _ e (SizeBounds.source_register_bound x src H hx o hr g hg e he)
  obtain ⟨a0,ha0⟩ := hex e he
  have hE := annotate_allSub e a0 ha0
  refine allSub_mono ?_ e (allSub_and e hE hB)
  rintro e' ⟨⟨a,ha⟩,hv,hann⟩
  have hb := hann a ha
  exact ⟨⟨a,ha,ub_of_annBound _ _ hb,ratBits_of_height _ _ hb.1,ratBits_of_height _ _ hb.2.1⟩,
    ratBits_of_height _ _ hv⟩

/-! ## All facets -/

/-- Annotation, jet and value-at-0 bounds for every register of every facet of `reference H x`
(annotation bound quadratic in `n`). -/
def AnnFitAt (cU dU cJ dJ : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ g, g∈o.facets → ∀ e, e∈facetExprs g →
      Expr.AllSub (fun e' => (∃ a, annotate e'=some a ∧ UB a (cU*(x.length+H x)^2+dU) ∧
          ratBits a.jet.value≤cJ*(x.length+H x)^2+dJ ∧ ratBits a.jet.slope≤cJ*(x.length+H x)^2+dJ) ∧
        ratBits (value 0 e')≤cJ*(x.length+H x)^2+dJ) e

def AnnFitStatement : Prop := ∃ cU dU cJ dJ : Nat, AnnFitAt cU dU cJ dJ

theorem arith_srcU (UF n2 : Nat) : 17040000000*n2+244300000≤17040000000*n2+(UF+244300000) := by omega
theorem arith_fixU (UF n2 : Nat) : UF≤17040000000*n2+(UF+244300000) := by omega
theorem arith_srcJ (A D n2 r : Nat) (h : r≤17040000000*n2+244300000+1) :
    r≤(A+17040000000)*n2+(D+244300000+1) := by
  have h3 : 17040000000*n2+244300000≤A*n2+17040000000*n2+(D+244300000) :=
    Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  have h4 := Nat.add_le_add_right h3 1
  have e : A*n2+17040000000*n2+(D+244300000)+1=(A+17040000000)*n2+(D+244300000+1) := by
    rw [Nat.add_mul,Nat.add_assoc (A*n2+17040000000*n2)]
  exact Nat.le_trans h (Nat.le_trans h4 (Nat.le_of_eq e))
theorem arith_fixJ (A D n2 r : Nat) (h : r≤A*n2+D) : r≤(A+17040000000)*n2+(D+244300000+1) := by
  have h2 : A*n2+D≤A*n2+17040000000*n2+(D+244300000+1) :=
    Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right D 244300000) (Nat.le_add_right _ 1))
  have e : A*n2+17040000000*n2+(D+244300000+1)=(A+17040000000)*n2+(D+244300000+1) := by rw [Nat.add_mul]
  exact Nat.le_trans h (Nat.le_trans h2 (Nat.le_of_eq e))

/-- **`AnnFitStatement` with explicit (unevaluated) constants.** -/
theorem ann_fit_at : AnnFitAt 17040000000
    (linVal tPhys.lin (Useq2 U0C (fixedR Xd0C XbC) 887) 0+Useq2 U0C (fixedR Xd0C XbC) 887+244300000)
    (45*pB 887*432+17040000000) ((45*(pB 887*(3251660959858021359002+109706)+qB 887)+54)+244300000+1) := by
  intro x src H hx o hr g hg e he
  have hex := reference_annotate x src hx H o hr g hg
  obtain ⟨cs,hlen,_,hcyc,_,_,hsplice⟩ :=
    reference_decomposition x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  rw [hsplice,splice_mem] at hg
  rcases hg with hs|hf
  · have hS := source_reg_facts x src hx H o hr g hs e he
      (fun e' he' => allSub_top _ (hex e' he'))
    refine allSub_mono ?_ e hS
    rintro e' ⟨⟨a,ha,hub,hjv,hjs⟩,hv⟩
    exact ⟨⟨a,ha,ub_mono hub (arith_srcU _ _),arith_srcJ _ _ _ _ hjv,arith_srcJ _ _ _ _ hjs⟩,
      arith_srcJ _ _ _ _ hv⟩
  · have hF := fixed_reg_facts x src H hx o hr cs hlen hcyc g (List.mem_of_mem_drop hf) e he
    refine allSub_mono ?_ e hF
    rintro e' ⟨⟨a,ha,hub,hjv,hjs⟩,hv⟩
    exact ⟨⟨a,ha,ub_mono hub (arith_fixU _ _),arith_fixJ _ _ _ _ hjv,arith_fixJ _ _ _ _ hjs⟩,
      arith_fixJ _ _ _ _ hv⟩

theorem ann_fit : AnnFitStatement := ⟨_,_,_,_,ann_fit_at⟩

end ConvexUnfolding.SectionI.Con
