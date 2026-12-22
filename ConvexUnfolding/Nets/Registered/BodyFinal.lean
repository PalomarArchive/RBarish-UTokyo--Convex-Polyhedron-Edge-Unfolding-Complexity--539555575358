module

public import ConvexUnfolding.Nets.Registered.EvalFitAssembly
public import ConvexUnfolding.Nets.Registered.WithReg4
public import ConvexUnfolding.Nets.Registered.ConstructFinal
public import ConvexUnfolding.Nets.Registered.Cert
public import ConvexUnfolding.Nets.Registered.CpCv
public import ConvexUnfolding.Nets.Registered.Squeeze
public import ConvexUnfolding.Nets.Registered.Sort
public import ConvexUnfolding.Nets.Registered.Adapters
public import ConvexUnfolding.Nets.Body.SizeBoundsFinal
public import ConvexUnfolding.Nets.Heights.CoeffHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The final `bodyW`: every piece plugged in

Module `ConvexUnfolding.Nets.Registered.BodyFinal`.

`certW` and `cpcvWOf` satisfy the specifications `Reg2.CertWSpec'` (with `AnnFit`) and
`Reg2.CpCvWSpec'` (with the vertex-coverage hypothesis). These differ from the specifications
`Reg.CertWSpec'` (`JetsFit`) and `Reg.CpCvWSpec'` used in
`ConvexUnfolding.Nets.Registered.CoreAssembly4`. This module proves the core specification for the
**same** program `coreW4` under the `Reg2` specifications (`coreW4_spec5`; the coverage hypothesis is
discharged from `physicalBody_spec`), and then fixes every piece:
* source data and evaluation: `ntW`, `labelsW`, `constructW`, `pointsValW`, `recordsValW sortLabelW`;
* certificate, schedule, lookup and sort: `certW`, `cpcvWOf labelsW`, `squeezePowW`,
  `vertWOf labelsW`, `sortW`, `sortLabelW`;
* budgets `budKF = quadW cK dK` (from `SqueezeBound 8000 200000`, `size_bounds_quad` and
  `TBitBound 24 0` from `source_sizes`) and `budEF = quadW cE dE`.

The constants of `size_bounds_quad`, `MacroRegFacts` and `AnnFitStatement` are only known to exist; they are
fixed by `Classical.epsilon`, so `budKF`, `budEF` and `bodyW` are noncomputable definitions (logically
ordinary functions `W → W`).

Proved:
* **`bodyW_polyTime : PolyTime bodyW`** — no hypothesis (every input word);
* `kBound_final : KBoundG budKF Ext.coeffHeight` — no hypothesis;
* **`bodyW_meaning_of`**: `MacroRegFacts → AnnFitStatement → RegCoverAll constructW Ext.coeffHeight →
  BodyMeaning bodyW encodeData (Con.bodyData Ext.coeffHeight)`;
* `bodyW_contract_of`: the three constructor obligations of `Interface.reduction_from_contract` under the same
  three hypotheses; `bodyW_meaning_of_source` with the source half instead of `AnnFitStatement`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-! ## The core specification under the `Reg2` specifications -/

def CorePieces.AllSpecs5 (P : CorePieces) (H : W → Nat) : Prop :=
  NTSpec P.ntW ∧ ConstructSpec P.constructW H ∧ LabelsSpecU P.labelsW ∧ PointsValSpec' P.pointsValW ∧
    RecordsValSpec' P.recordsValW ∧ Reg2.CertWSpec' P.certW ∧ Reg2.CpCvWSpec' P.cpcvW ∧ SqueezeWSpec P.sqW ∧
    VertexWSpec' P.vertW ∧ SortWSpec P.sortW

/-- **`CoreSpec` of `coreW4` under the `Reg2` specifications.** -/
theorem coreW4_spec5 (P : CorePieces) (budK budE : W → W) (H : W → Nat) (hs : P.AllSpecs5 H)
    (hk : KBoundG budK H) (hfit : EvalFitG P.constructW budE H) (hfitA : EvalFitA P.constructW budE H) :
    CoreSpec (coreW4 P budK budE) H := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := hs
  intro x src hx
  obtain ⟨o,ho⟩ := reference_some H hx
  obtain ⟨p,hp,_,hn,_,_,_,_,hflen,_,hcheck,_,hdom,hstore,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e : p=o := Con.output_unique _ _ _ p o hp ho
  subst e
  obtain ⟨hkeq,hbody,_,_,_,_,_,_,hlabels,_⟩ := Con.physicalBody_spec H x src hx p ho
  have hfit' := hfit x src hx p ho
  have hfitA' := hfitA x src hx p ho
  generalize ha : pairWords x (List.replicate (H x) true)=a
  rw [ha] at hfit' hfitA'
  have hfa : firstWord a=x := by rw [← ha, firstWord_pair]
  have hsa : secondWord a=List.replicate (H x) true := by rw [← ha, secondWord_pair]
  obtain ⟨nw,tw,hntx,hnv,htv⟩ := hnt x src hx
  have hN : P.nW a=nw := by simp [CorePieces.nW,hfa,hntx]
  have hT : P.tW a=tw := by simp [CorePieces.tW,hfa,hntx]
  obtain ⟨nodes,hcw⟩ := hcon x src hx p ho
  rw [ha] at hcw
  obtain ⟨hfs,hfn⟩ := hfit' nodes hcw
  obtain ⟨hf0,hfj⟩ := hfitA' nodes hcw
  have hcwa : P.cwW a=P.constructW a := rfl
  -- vertex coverage
  have hsome : ∀ i, i<Con.vertexCount p → ∃q, Con.vertexExpr p i=some q := by
    intro i hi
    rw [hstore i hi]
    cases hq : (Con.pointStore p (SectionB.FiniteSchedule.compressionBits (H x))).points i with
    | some q => exact ⟨q,rfl⟩
    | none => exact absurd hi ((hdom i).mp hq)
  have hcovV : ∀ v, v<Con.vertexCount p → (Con.vertexExpr p v).isSome := by
    intro v hv; obtain ⟨q,hq⟩ := hsome v hv; rw [hq]; rfl
  -- certificate
  obtain ⟨aw,a0w,hcer,hav,ha0v⟩ := hcert (budE a) _ nodes _ p.certificate hcw hfj hcheck
  have hA : P.aW4 budE a=aw := by simp [CorePieces.aW4,hcwa,hcer]
  have hA0 : P.a0W4 budE a=a0w := by simp [CorePieces.a0W4,hcwa,hcer]
  -- Cp, Cv
  have hnv' : value nw=Con.nOf p := by rw [hnv,hn]
  have hpad : P.nwPad a=nw++List.replicate (12*x.length+0) false := by
    simp [CorePieces.nwPad,pairWith,hN,hfa,shiftW_spec,budgetW_spec]
  have hpv : value (P.nwPad a)=Con.nOf p := by rw [hpad,value_append_false,hnv']
  have hpl : value (P.nwPad a)≤(P.nwPad a).length+901 := by
    rw [hpv,hn]; have := srcN_le hx; rw [hpad]; simp; omega
  obtain ⟨cpw,cvw,hcc,hcpv,hcvv⟩ := hcpcv (budE a) p (P.nwPad a) _ nodes hpv hpl hcw hcovV hf0
  have hCp : P.cpW4 budE a=cpw := by simp [CorePieces.cpW4,hcwa,hcc]
  have hCv : P.cvW4 budE a=cvw := by simp [CorePieces.cvW4,hcwa,hcc]
  -- squeeze power
  have hkv : value (P.kW4 budE a)=(Con.schedule H x).k := by
    rw [hkeq]
    simp only [CorePieces.kW4,hN,hT,hA,hA0,hCp,hCv,hsa]
    rw [hsq]
    simp only [lenW_value,List.length_replicate,hnv,htv,hav,ha0v,hcpv,hcvv]
  have hkb := hk x src hx p ho
  rw [ha,← hkeq] at hkb
  have hkU : P.kU4 budK budE a=List.replicate (Con.schedule H x).k true := by
    have hm : min (Con.schedule H x).k (budK a).length=(Con.schedule H x).k := Nat.min_eq_left hkb
    rw [CorePieces.kU4,unaryClampW_spec,hkv,hm]
  have hsw : Represents (P.sW4 budK budE a) (Con.squeezeOf (Con.schedule H x).k) := by
    show Represents (squeezeW (P.kU4 budK budE a)) _
    rw [hkU]
    simpa using squeezeW_represents (List.replicate (Con.schedule H x).k true)
  -- vertices
  obtain ⟨pws,hvw,hplen,hpr⟩ := hvert p (P.nwPad a) _ nodes hpv hpl hcw
  have hes : ListRel (PointRep nodes) pws ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)) := by
    apply ListRel.of_getElem
    · simp [hplen]
    · intro i h1 h2
      have hi : i<Con.vertexCount p := by rw [← hplen]; exact h1
      obtain ⟨q,hq⟩ := hsome i hi
      have : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p))[i]'h2=q := by
        simp [Con.vertexE3,hq]
      rw [this]
      exact hpr i h1 q hq
  obtain ⟨vws,hvv,hvrel⟩ := hpts (budE a) _ nodes _ _ _ pws _ hcw hsw hfs hfn hes
  have hverts : P.verts4 budK budE a=encodeList vws := by
    simp only [CorePieces.verts4,hcwa,hvw]; exact hvv
  -- faces
  have hun : P.unaryN a=List.replicate (srcN x) true := by
    have hm : min (srcN x) (12*x.length+0)=srcN x := Nat.min_eq_left (by have := srcN_le hx; omega)
    rw [CorePieces.unaryN,hN,hfa,unaryClampW_spec,budgetW_spec,List.length_replicate,hnv,hm]
  obtain ⟨lws,hlw,hlrel⟩ := hlab (srcN x)
  obtain ⟨rws,hrw,hrrel⟩ := hrec (budE a) _ nodes _ _ _ lws _ hcw hsw hfs hfn hlrel
  rw [← hlabels] at hrrel
  obtain ⟨ws',hsw',hsrel⟩ := hsort rws _ hrrel
  have hfaces : P.faces4 budK budE a=encodeList ws' := by
    simp only [CorePieces.faces4,hun,hcwa,hlw,hrw,hsw']
  rw [hbody]
  refine ⟨vws,ws',?_,?_,?_⟩
  · simp only [coreW4,hverts,hfaces]
  · have e : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)).map
        (physAt (Con.squeezeOf (Con.schedule H x).k))=
        (List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)) := by
      rw [List.map_map]; rfl
    show ListRel RepresentsPoint vws
      ((List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)))
    rw [← e]; exact hvrel
  · simpa [Con.physicalBodyAt,Con.records] using hsrel

theorem bodyW4_meaning5 (P : CorePieces) (budK budE : W → W) (hs : P.AllSpecs5 Ext.coeffHeight)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG P.constructW budE Ext.coeffHeight)
    (hfitA : EvalFitA P.constructW budE Ext.coeffHeight) :
    BodyMeaning (bodyW4 P budK budE) encodeData (Con.bodyData Ext.coeffHeight) := by
  intro x src hx
  have hc := coreW4_spec5 P budK budE Ext.coeffHeight hs hk hfit hfitA x src hx
  simp only [bodyW4,pairWith,sanitizeW_valid hx,Ext.heightUW_eq]
  exact encW_spec hc

/-! ## The pieces -/

/-- The pieces of the final constructor. -/
def piecesFinal : CorePieces :=
  ⟨Reg3.ntW,constructW,Reg3.labelsW,Reg4.pointsValW,Reg4.recordsValW Reg2.sortLabelW,Reg2.certW,
    Reg2.cpcvWOf Reg3.labelsW,Reg2.squeezePowW,Reg2.vertWOf Reg3.labelsW,Reg2.sortW⟩

theorem piecesFinal_polyTime : piecesFinal.AllPolyTime := by
  obtain ⟨_,_,pp,pr⟩ := Reg4.reg4_pieces Reg2.sortLabelW Reg2.sortLabelW_spec Reg2.sortLabelW_polyTime
  simp only [CorePieces.AllPolyTime,piecesFinal]
  exact ⟨Reg3.ntW_polyTime,constructW_polyTime_all,Reg3.labelsW_polyTime,pp,pr,Reg2.certW_polyTime,
    Reg2.cpcvWOf_polyTime _ Reg3.labelsW_polyTime,Reg2.squeezePowW_polyTime,
    Reg2.vertWOf_polyTime _ Reg3.labelsW_polyTime,Reg2.sortW_polyTime⟩

theorem piecesFinal_specs (H : W → Nat) : piecesFinal.AllSpecs5 H := by
  obtain ⟨sp,sr,_,_⟩ := Reg4.reg4_pieces Reg2.sortLabelW Reg2.sortLabelW_spec Reg2.sortLabelW_polyTime
  simp only [CorePieces.AllSpecs5,piecesFinal]
  exact ⟨Reg3.ntW_spec,constructW_spec_all H,Reg3.labelsW_specU,sp,sr,Reg2.certW_spec,
    Reg2.cpcvWOf_spec _ Reg3.labelsW_specU,Reg2.squeezePowW_spec,Reg2.vertWOf_spec' _ Reg3.labelsW_specU,
    Reg2.sortW_spec⟩

/-! ## Budgets -/

/-- Constants of `size_bounds_quad` (fixed by choice). -/
noncomputable def sizeK : Nat × Nat :=
  Classical.epsilon (fun p : Nat × Nat => ∀ H, SizeFitQ p.1 p.2 H)

theorem sizeK_spec (H : W → Nat) : SizeFitQ sizeK.1 sizeK.2 H := by
  have h : ∃ p : Nat × Nat, ∀ H, SizeFitQ p.1 p.2 H := by
    obtain ⟨c,d,h⟩ := sizeFitQ_of_statement Con.size_bounds_quad
    exact ⟨(c,d),h⟩
  exact Classical.epsilon_spec h H

theorem tBit_final : TBitBound 24 0 := by
  intro x src hx
  have h := Ext.source_sizes hx
  omega

def cKOf (cS : Nat) : Nat := 8000*(13+24+2*cS)
def dKOf (dS : Nat) : Nat := 8000*(0+2*dS)+200000

/-- The squeeze-power clamp. -/
noncomputable def budKF : W → W := quadW (cKOf sizeK.1) (dKOf sizeK.2)

/-- **`KBoundG` for the final clamp, no hypothesis.** -/
theorem kBound_final : KBoundG budKF Ext.coeffHeight :=
  kBoundQ_of 8000 200000 sizeK.1 sizeK.2 24 0 Ext.coeffHeight Reg2.squeeze_bound (sizeK_spec _) tBit_final

/-- The explicit register-bit constants (never evaluated). -/
def c1F : Nat := 45*Con.pB 887*(2*(7541324813229314871+1)+432)+2159394272
def d1F : Nat := (45*(Con.pB 887*(3251660959858021359002+109706)+Con.qB 887)+54)+30950745

theorem regBits_final : RegBitsC c1F d1F := regBitsC_explicit

/-- Constants of `MacroRegFacts` and `AnnFitStatement` (fixed by choice). -/
noncomputable def macroK : Nat × Nat := Classical.epsilon (fun p : Nat × Nat => MacroRegFactsC p.1 p.2)
noncomputable def annK : Nat × Nat × Nat :=
  Classical.epsilon (fun p : Nat × Nat × Nat => AnnFitStatementC p.1 p.2.1 p.2.2)

theorem macroK_spec (h : MacroRegFacts) : MacroRegFactsC macroK.1 macroK.2 := by
  obtain ⟨U,c,h⟩ := h
  exact Classical.epsilon_spec (p:=fun p : Nat × Nat => MacroRegFactsC p.1 p.2) ⟨(U,c),h⟩

theorem annK_spec (h : AnnFitStatement) : AnnFitStatementC annK.1 annK.2.1 annK.2.2 := by
  obtain ⟨U,c,d,h⟩ := h
  exact Classical.epsilon_spec (p:=fun p : Nat × Nat × Nat => AnnFitStatementC p.1 p.2.1 p.2.2) ⟨(U,c,d),h⟩

/-- Coefficients of the evaluation budget. -/
def cEOf (c1 cB cM cJ : Nat) : Nat := 2*(c1*(cB+1)+2*cM*cB+cB)+4*cJ
def dEOf (c1 d1 dB UM cM UJ dJ : Nat) : Nat :=
  2*(c1*dB+d1+cM*(2*dB+1)+dB+1)+(4*dJ+4*cM+4*UM+4*UJ+3)

theorem budE_both (c1 d1 cB dB UM cM UJ cJ dJ : Nat) (a : W) :
    2*((c1*(cB+1)+2*cM*cB+cB)*(a.length*a.length)+(c1*dB+d1+cM*(2*dB+1)+dB+1))≤
      (quadW (cEOf c1 cB cM cJ) (dEOf c1 d1 dB UM cM UJ dJ) a).length ∧
    4*cJ*(a.length*a.length)+(4*dJ+4*cM+4*UM+4*UJ+3)≤
      (quadW (cEOf c1 cB cM cJ) (dEOf c1 d1 dB UM cM UJ dJ) a).length := by
  rw [quadW_spec,List.length_replicate]
  unfold cEOf dEOf
  generalize a.length*a.length=a2
  generalize c1*(cB+1)+2*cM*cB+cB=A
  have e : (2*A+4*cJ)*a2=2*(A*a2)+4*cJ*a2 := by grind
  constructor <;> omega

/-- The evaluation budget. -/
noncomputable def budEF : W → W :=
  quadW (cEOf c1F (cKOf sizeK.1) macroK.2 annK.2.1)
    (dEOf c1F d1F (dKOf sizeK.2) macroK.1 macroK.2 annK.1 annK.2.2)

theorem budKF_polyTime : PolyTime budKF := quadW_polyTime _ _
theorem budEF_polyTime : PolyTime budEF := quadW_polyTime _ _

/-! ## The final constructor -/

/-- **The registered body constructor**. -/
noncomputable def bodyW : W → W := bodyW4 piecesFinal budKF budEF

/-- **`PolyTime bodyW` on every input word, with no hypothesis.** -/
theorem bodyW_polyTime : PolyTime bodyW :=
  bodyW4_polyTime piecesFinal budKF budEF piecesFinal_polyTime budKF_polyTime budEF_polyTime

theorem evalFitG_final (hM : MacroRegFacts) (hcov : RegCoverAll constructW Ext.coeffHeight) :
    EvalFitG constructW budEF Ext.coeffHeight :=
  evalFitG_of constructW budEF Ext.coeffHeight macroK.1 macroK.2 c1F d1F (cKOf sizeK.1) (dKOf sizeK.2)
    (macroK_spec hM) regBits_final kBound_final hcov (fun a => (budE_both _ _ _ _ _ _ _ _ _ a).1)

theorem evalFitA_final (hM : MacroRegFacts) (hJ : AnnFitStatement)
    (hcov : RegCoverAll constructW Ext.coeffHeight) : EvalFitA constructW budEF Ext.coeffHeight :=
  evalFitA_of constructW budEF Ext.coeffHeight macroK.1 macroK.2 annK.1 annK.2.1 annK.2.2
    (macroK_spec hM) (annK_spec hJ) hcov (fun a => (budE_both _ _ _ _ _ _ _ _ _ a).2)

/-- **`bodyW_meaning`** from the remaining register-level hypotheses. -/
theorem bodyW_meaning_of (hM : MacroRegFacts) (hJ : AnnFitStatement)
    (hcov : RegCoverAll constructW Ext.coeffHeight) :
    BodyMeaning bodyW encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyW4_meaning5 piecesFinal budKF budEF (piecesFinal_specs _) kBound_final
    (evalFitG_final hM hcov) (evalFitA_final hM hJ hcov)

/-- The three constructor obligations of `Interface.reduction_from_contract`. -/
theorem bodyW_contract_of (hM : MacroRegFacts) (hJ : AnnFitStatement)
    (hcov : RegCoverAll constructW Ext.coeffHeight) :
    PolyTime bodyW ∧ EncodeSpec encodeData ∧ BodyMeaning bodyW encodeData (Con.bodyData Ext.coeffHeight) :=
  ⟨bodyW_polyTime,encodeData_spec,bodyW_meaning_of hM hJ hcov⟩

/-- The source half suffices in place of `AnnFitStatement` (the fixed half is proved). -/
def SourceRegFacts : Prop := ∃ U cJ dJ : Nat, SourceRegFactsC U cJ dJ

theorem annFitStatement_of_sourceFacts (h : SourceRegFacts) : AnnFitStatement := by
  obtain ⟨U,c,d,h⟩ := h
  exact ⟨_,_,_,annFitStatement_of_source U c d h⟩

theorem bodyW_meaning_of_source (hM : MacroRegFacts) (hS : SourceRegFacts)
    (hcov : RegCoverAll constructW Ext.coeffHeight) :
    BodyMeaning bodyW encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyW_meaning_of hM (annFitStatement_of_sourceFacts hS) hcov

end ConvexUnfolding.SectionI.Reg
