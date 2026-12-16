module

public import ConvexUnfolding.Nets.Registered.CoreAssembly3
public import ConvexUnfolding.Nets.Heights.HeightUnary

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Core assembly with REG2's bounded certificate, `Cp/Cv` and vertex specifications

Module `ConvexUnfolding.Nets.Registered.CoreAssembly4`. Earlier assemblies are kept.

REG2 showed (the design notes §1–§2) that `VertexWSpec`, `CpCvWSpec` and
`CertWSpec` cannot hold for any `PolyTime` program as stated. This module adopts REG2's variants
verbatim:
* `VertexWSpec'`: extra hypothesis `value nw ≤ |nw| + 901`. The core feeds `nw ++ 0^(12|x|)`,
  which has the same value (`value_append_false`) and is long enough by `srcN_le`.
* `CpCvWSpec'` (budget word first, `NodesFit0 B nodes`: every register value at `u = 0` fits).
* `CertWSpec'` (budget word first, `JetsFit B nodes`: every register jet fits).

These are the binding Lean definitions; REG2 proves them. The size-fit conditions are the new
register-level obligation `EvalFitC`, discharged together with `EvalFitG` from per-register bounds
.

Proved: `value_append_false`, `coreW4_polyTime`, **`coreW4_spec`**, `bodyW4`, `bodyW4_polyTime`,
`bodyW4_meaning`, `reg_contract4` (HGT's unary height).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-! ## REG2's bounded specifications -/

def VertexWSpec' (vertW : W → W) : Prop :=
  ∀(o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    value nw≤nw.length+901 → CircuitsRep w nodes o.facets →
      ∃pws : List W, vertW (pairWords nw w)=encodeList pws ∧ pws.length=Con.vertexCount o ∧
        ∀v (hv : v<pws.length) e, Con.vertexExpr o v=some e → PointRep nodes (pws[v]'hv) e

/-- `u = 0` values of all registers fit. -/
def NodesFit0 (B : W) (nodes : List Node) : Prop := NodesFit B nodes 0

def CpCvWSpec' (cpcvW : W → W) : Prop :=
  ∀(B : W) (o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    value nw≤nw.length+901 → CircuitsRep w nodes o.facets → NodesFit0 B nodes →
      ∃cpw cvw, cpcvW (pairWords B (pairWords nw w))=pairWords cpw cvw ∧
        value cpw=Con.Cp o ∧ value cvw=Con.Cv o

/-- Jets (value and slope) of every register fit. -/
def JetsFit (B : W) (nodes : List Node) : Prop :=
  ∀(i : Nat) (n : Node), nodes[i]?=some n →
    ratSize n.annotation.jet.value≤B.length ∧ ratSize n.annotation.jet.slope≤B.length

def CertWSpec' (certW : W → W) : Prop :=
  ∀(B w : W) nodes fs (cert : SectionC.LiteralBodyCertificate.Certificate), CircuitsRep w nodes fs →
    JetsFit B nodes → SectionC.LiteralBodyCertificate.checkBody fs=some cert →
      ∃aw a0w, certW (pairWords B w)=pairWords aw a0w ∧ value aw=cert.error ∧ value a0w=cert.domain

/-- REG's register-level obligation for REG2's programs. -/
def EvalFitC (constructW budE : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o → ∀nodes : List Node,
    CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets →
    NodesFit0 (budE (pairWords x (List.replicate (H x) true))) nodes ∧
      JetsFit (budE (pairWords x (List.replicate (H x) true))) nodes

/-- All piece specifications, with REG2's bounded variants. -/
def CorePieces.AllSpecs4 (P : CorePieces) (H : W → Nat) : Prop :=
  NTSpec P.ntW ∧ ConstructSpec P.constructW H ∧ LabelsSpecU P.labelsW ∧ PointsValSpec' P.pointsValW ∧
    RecordsValSpec' P.recordsValW ∧ CertWSpec' P.certW ∧ CpCvWSpec' P.cpcvW ∧ SqueezeWSpec P.sqW ∧
    VertexWSpec' P.vertW ∧ SortWSpec P.sortW

theorem value_replicate_false (m : Nat) : value (List.replicate m false)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => show bit false+2*value (List.replicate m false)=0; rw [ih]; rfl

theorem value_append_false (w : W) (m : Nat) : value (w++List.replicate m false)=value w := by
  induction w with
  | nil => exact value_replicate_false m
  | cons b w ih => show bit b+2*value (w++List.replicate m false)=bit b+2*value w; rw [ih]

/-! ## The core program -/

namespace CorePieces

variable (P : CorePieces) (budK budE : W → W)

/-- `N` padded with `12·|x|` high zeros (same value, long enough for `VertexWSpec'`). -/
def nwPad (a : W) : W :=
  appendWord (pairWith P.nW (fun a => shiftW (fun _ => false) (budgetW 12 0 (firstWord a))) a)
def aW4 (a : W) : W := firstWord (P.certW (pairWords (budE a) (P.cwW a)))
def a0W4 (a : W) : W := secondWord (P.certW (pairWords (budE a) (P.cwW a)))
def cpW4 (a : W) : W := firstWord (P.cpcvW (pairWords (budE a) (pairWords (P.nwPad a) (P.cwW a))))
def cvW4 (a : W) : W := secondWord (P.cpcvW (pairWords (budE a) (pairWords (P.nwPad a) (P.cwW a))))
def kW4 (a : W) : W :=
  P.sqW (pairWords (P.nW a) (pairWords (P.tW a) (pairWords (lenW (secondWord a))
    (pairWords (P.aW4 budE a) (pairWords (P.a0W4 budE a) (pairWords (P.cvW4 budE a) (P.cpW4 budE a)))))))
def kU4 (a : W) : W := unaryClampW (pairWords (P.kW4 budE a) (budK a))
def sW4 (a : W) : W := squeezeW (P.kU4 budK budE a)
def verts4 (a : W) : W :=
  P.pointsValW (pairWords (budE a) (pairWords (P.cwW a) (pairWords (P.sW4 budK budE a)
    (P.vertW (pairWords (P.nwPad a) (P.cwW a))))))
def faces4 (a : W) : W :=
  P.sortW (P.recordsValW (pairWords (budE a) (pairWords (P.cwW a) (pairWords (P.sW4 budK budE a)
    (P.labelsW (P.unaryN a))))))

end CorePieces

/-- **The registered core program** (REG2's bounded interfaces). -/
def coreW4 (P : CorePieces) (budK budE : W → W) (a : W) : W :=
  pairWords (P.verts4 budK budE a) (P.faces4 budK budE a)

theorem coreW4_polyTime (P : CorePieces) (budK budE : W → W) (h : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) : PolyTime (coreW4 P budK budE) := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := h
  have pw := fun (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) => pairWith_polyTime f g hf hg
  have hn : PolyTime P.nW :=
    polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have ht : PolyTime P.tW :=
    polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have hcw : PolyTime P.cwW := hcon
  have hpad : PolyTime P.nwPad :=
    polyTime_comp (g:=appendWord) appendWord_polyTime (pw _ _ hn
      (polyTime_comp (g:=shiftW _) (shiftW_polyTime _)
        (polyTime_comp (g:=budgetW 12 0) (budgetW_polyTime 12 0) firstWord_polyTime)))
  have hce : PolyTime (fun a => P.certW (pairWords (budE a) (P.cwW a))) :=
    polyTime_comp (g:=P.certW) hcert (pw _ _ hE hcw)
  have ha : PolyTime (P.aW4 budE) := polyTime_comp (g:=firstWord) firstWord_polyTime hce
  have ha0 : PolyTime (P.a0W4 budE) := polyTime_comp (g:=secondWord) secondWord_polyTime hce
  have hcc : PolyTime (fun a => P.cpcvW (pairWords (budE a) (pairWords (P.nwPad a) (P.cwW a)))) :=
    polyTime_comp (g:=P.cpcvW) hcpcv (pw _ _ hE (pw _ _ hpad hcw))
  have hcp : PolyTime (P.cpW4 budE) := polyTime_comp (g:=firstWord) firstWord_polyTime hcc
  have hcv : PolyTime (P.cvW4 budE) := polyTime_comp (g:=secondWord) secondWord_polyTime hcc
  have hh : PolyTime (fun a => lenW (secondWord a)) :=
    polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime
  have hk : PolyTime (P.kW4 budE) :=
    polyTime_comp (g:=P.sqW) hsq (pw _ _ hn (pw _ _ ht (pw _ _ hh (pw _ _ ha (pw _ _ ha0 (pw _ _ hcv hcp))))))
  have hku : PolyTime (P.kU4 budK budE) :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hk hK)
  have hs : PolyTime (P.sW4 budK budE) := polyTime_comp (g:=squeezeW) squeezeW_polyTime hku
  have hun : PolyTime P.unaryN :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hn
      (polyTime_comp (g:=budgetW 12 0) (budgetW_polyTime 12 0) firstWord_polyTime))
  have hv : PolyTime (P.verts4 budK budE) :=
    polyTime_comp (g:=P.pointsValW) hpts (pw _ _ hE (pw _ _ hcw (pw _ _ hs
      (polyTime_comp (g:=P.vertW) hvert (pw _ _ hpad hcw)))))
  have hf : PolyTime (P.faces4 budK budE) :=
    polyTime_comp (g:=P.sortW) hsort (polyTime_comp (g:=P.recordsValW) hrec (pw _ _ hE (pw _ _ hcw
      (pw _ _ hs (polyTime_comp (g:=P.labelsW) hlab hun)))))
  exact pw _ _ hv hf

/-- **`CoreSpec` of the core program with REG2's bounded specifications.** -/
theorem coreW4_spec (P : CorePieces) (budK budE : W → W) (H : W → Nat) (hs : P.AllSpecs4 H)
    (hk : KBoundG budK H) (hfit : EvalFitG P.constructW budE H) (hfitC : EvalFitC P.constructW budE H) :
    CoreSpec (coreW4 P budK budE) H := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := hs
  intro x src hx
  obtain ⟨o,ho⟩ := reference_some H hx
  -- CON facts about o
  obtain ⟨p,hp,_,hn,_,_,_,_,hflen,_,hcheck,_,hdom,hstore,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e : p=o := Con.output_unique _ _ _ p o hp ho
  subst e
  obtain ⟨hkeq,hbody,_,_,_,_,_,_,hlabels,_⟩ := Con.physicalBody_spec H x src hx p ho
  -- the input word
  have hfit' := hfit x src hx p ho
  have hfitC' := hfitC x src hx p ho
  generalize ha : pairWords x (List.replicate (H x) true)=a
  rw [ha] at hfit' hfitC'
  have hfa : firstWord a=x := by rw [← ha, firstWord_pair]
  have hsa : secondWord a=List.replicate (H x) true := by rw [← ha, secondWord_pair]
  -- N, T
  obtain ⟨nw,tw,hntx,hnv,htv⟩ := hnt x src hx
  have hN : P.nW a=nw := by simp [CorePieces.nW,hfa,hntx]
  have hT : P.tW a=tw := by simp [CorePieces.tW,hfa,hntx]
  -- circuits
  obtain ⟨nodes,hcw⟩ := hcon x src hx p ho
  rw [ha] at hcw
  obtain ⟨hfs,hfn⟩ := hfit' nodes hcw
  obtain ⟨hf0,hfj⟩ := hfitC' nodes hcw
  have hcwa : P.cwW a=P.constructW a := rfl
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
  obtain ⟨cpw,cvw,hcc,hcpv,hcvv⟩ := hcpcv (budE a) p (P.nwPad a) _ nodes hpv hpl hcw hf0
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
      have hsome : ∃q, Con.vertexExpr p i=some q := by
        rw [hstore i hi]
        cases hq : (Con.pointStore p (SectionB.FiniteSchedule.compressionBits (H x))).points i with
        | some q => exact ⟨q,rfl⟩
        | none => exact absurd hi ((hdom i).mp hq)
      obtain ⟨q,hq⟩ := hsome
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


/-! ## The constructor (HGT's unary height) -/

def bodyW4 (P : CorePieces) (budK budE : W → W) (x : W) : W :=
  encW (coreW4 P budK budE (pairWith (fun x => x) Ext.heightUW (sanitizeW x)))

theorem bodyW4_polyTime (P : CorePieces) (budK budE : W → W) (h : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) : PolyTime (bodyW4 P budK budE) :=
  polyTime_comp (g:=encW) encW_polyTime
    (polyTime_comp (g:=coreW4 P budK budE) (coreW4_polyTime P budK budE h hK hE)
      (polyTime_comp (g:=pairWith (fun x => x) Ext.heightUW)
        (pairWith_polyTime _ _ polyTime_id Ext.heightUW_polyTime) sanitizeW_polyTime))

theorem bodyW4_meaning (P : CorePieces) (budK budE : W → W) (hs : P.AllSpecs4 Ext.coeffHeight)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG P.constructW budE Ext.coeffHeight)
    (hfitC : EvalFitC P.constructW budE Ext.coeffHeight) :
    BodyMeaning (bodyW4 P budK budE) encodeData (Con.bodyData Ext.coeffHeight) := by
  intro x src hx
  have hc := coreW4_spec P budK budE Ext.coeffHeight hs hk hfit hfitC x src hx
  simp only [bodyW4,pairWith,sanitizeW_valid hx,Ext.heightUW_eq]
  exact encW_spec hc

/-- **REG's three obligations of `Interface.reduction_from_contract`** (REG2's bounded interfaces). -/
theorem reg_contract4 (P : CorePieces) (budK budE : W → W) (hp : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) (hs : P.AllSpecs4 Ext.coeffHeight)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG P.constructW budE Ext.coeffHeight)
    (hfitC : EvalFitC P.constructW budE Ext.coeffHeight) :
    PolyTime (bodyW4 P budK budE) ∧ EncodeSpec encodeData ∧
      BodyMeaning (bodyW4 P budK budE) encodeData (Con.bodyData Ext.coeffHeight) :=
  ⟨bodyW4_polyTime P budK budE hp hK hE,encodeData_spec,bodyW4_meaning P budK budE hs hk hfit hfitC⟩

end ConvexUnfolding.SectionI.Reg
