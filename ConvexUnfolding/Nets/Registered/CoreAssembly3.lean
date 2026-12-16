module

public import ConvexUnfolding.Nets.Registered.KBound

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Core assembly with generic budget programs; quadratic size bounds

Module `ConvexUnfolding.Nets.Registered.CoreAssembly3`. The modules `ConvexUnfolding.Nets.Registered.CoreAssembly` and
`ConvexUnfolding.Nets.Registered.CoreAssembly2` are kept.

CON reports that `C_v` grows like `N·L`, so the linear `Con.SizeBoundsStatement` is very likely
false. The bound is now `Con.SizeBoundsQuadStatement`: the right-hand side is
`c·(|x|+H)^2 + d`. To avoid further churn, the budgets of the core program are now **arbitrary
registered programs** `budK` (clamp of the unary squeeze power) and `budE` (evaluation budget).
They come with the generic hypotheses:

* `KBoundG budK H`: `squeezePower … ≤ |budK (pairWords x 1^H)|` on valid words;
* `EvalFitG constructW budE H`: the squeeze and every register value at `u = s*s` have
  `ratSize ≤ |budE (pairWords x 1^H)|`.

The quadratic budget `quadW c d a = replicate (c*|a|^2+d) true` is registered (`quadW_spec`,
`quadW_polyTime`), and `kBoundQ_of` derives `KBoundG (quadW …)` from REG2's `SqueezeBound`,
the quadratic size fit `SizeFitQ` (that is `Con.SizeBoundsQuadStatement`), and `TBitBound`.

Proved: `quadW_spec`, `quadW_polyTime`, `coreWOfG_polyTime`, **`coreWOfG_spec`**, `kBoundQ_of`,
`kBoundQ_exists`, `bodyWG`, `bodyWG_polyTime`, `bodyWG_meaning`, `reg_contractG`.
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

/-! ## Quadratic budget -/

/-- One round: append `|first|` copies of `true` to the second field. -/
def sqStep : W → W :=
  pairWith firstWord (fun a => appendWord (pairWith (fun a => shiftW (fun _ => true) (firstWord a))
    secondWord a))

theorem sqStep_polyTime : PolyTime sqStep :=
  pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=shiftW _) (shiftW_polyTime _) firstWord_polyTime)
      secondWord_polyTime))

theorem sqStep_first (y : W) : firstWord (sqStep y)=firstWord y := by simp [sqStep,pairWith]

theorem sqStep_second (y : W) :
    secondWord (sqStep y)=List.replicate (firstWord y).length true++secondWord y := by
  simp [sqStep,pairWith,shiftW_spec,List.map_const']

theorem iter_sqStep : ∀(i : Nat) (a : W), firstWord (iter sqStep i a)=firstWord a ∧
    (secondWord (iter sqStep i a)).length=(secondWord a).length+i*(firstWord a).length := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    obtain ⟨h1,h2⟩ := ih a
    rw [iter_succ_outer,sqStep_first,sqStep_second,h1,List.length_append,List.length_replicate,h2]
    refine ⟨rfl,?_⟩
    rw [Nat.succ_mul]; omega

theorem iter_sq_second : ∀(i : Nat) (c : W), secondWord c=[] →
    secondWord (iter sqStep i c)=List.replicate (i*(firstWord c).length) true := by
  intro i
  induction i with
  | zero => intro c hc; simp [hc]
  | succ i ih =>
    intro c hc
    rw [iter_succ_outer,sqStep_second,(iter_sqStep i c).1,ih c hc,List.replicate_append_replicate]
    congr 1; rw [Nat.succ_mul]; omega

theorem iterate_sqStep_polyTime : PolyTime (iterateWord sqStep) := by
  apply iterateWord_polyTime sqStep sqStep_polyTime (fun L => L+(2*L+1+L*L))
    (PolynomialBound.identity.add ((((PolynomialBound.constant 2).mul PolynomialBound.identity).add
      (PolynomialBound.constant 1)).add (PolynomialBound.identity.mul PolynomialBound.identity)))
  intro L a b hlen i hi
  cases i with
  | zero => simp; omega
  | succ i =>
    obtain ⟨h1,h2⟩ := iter_sqStep (i+1) a
    have p := projections_length a
    have e : iter sqStep (i+1) a=pairWords (firstWord (iter sqStep i a))
        (appendWord (pairWords (shiftW (fun _ => true) (firstWord (iter sqStep i a)))
          (secondWord (iter sqStep i a)))) := by
      rw [iter_succ_outer]; rfl
    have hl : (iter sqStep (i+1) a).length=2*(firstWord a).length+1+
        (secondWord (iter sqStep (i+1) a)).length := by
      rw [e,Complexity.pairWords_length,(iter_sqStep i a).1]
      simp only [secondWord_pair]
    rw [hl,h2]
    have hm : (i+1)*(firstWord a).length≤L*L := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- `|a|^2` copies of `true`. -/
def sqLenW (a : W) : W := secondWord (iterateWith sqStep (pairWith (fun a => a) (constWord [])) (fun a => a) a)

theorem sqLenW_spec (a : W) : sqLenW a=List.replicate (a.length*a.length) true := by
  have h := iter_sq_second a.length (pairWords a []) (by simp)
  simp only [firstWord_pair] at h
  simp only [sqLenW,iterateWith,pairWith,constWord]
  rw [h]

theorem sqLenW_polyTime : PolyTime sqLenW :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _ iterate_sqStep_polyTime
      (pairWith_polyTime _ _ polyTime_id (constWord_polyTime [])) polyTime_id)

/-- `quadW c d a = replicate (c*|a|*|a|+d) true`. -/
def quadW (c d : Nat) (a : W) : W := budgetW c d (sqLenW a)

theorem quadW_spec (c d : Nat) (a : W) : quadW c d a=List.replicate (c*(a.length*a.length)+d) true := by
  simp [quadW,budgetW_spec,sqLenW_spec]

theorem quadW_polyTime (c d : Nat) : PolyTime (quadW c d) :=
  polyTime_comp (g:=budgetW c d) (budgetW_polyTime c d) sqLenW_polyTime

/-! ## Generic budget hypotheses -/

/-- The clamp `budK` of the unary squeeze power does not bite on valid words. -/
def KBoundG (budK : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o →
    SectionB.FiniteSchedule.squeezePower (SectionB.FiniteSchedule.withDefaults (srcN x) (srcT x) (H x)
      o.certificate.error o.certificate.domain (Con.Cv o) (some (Con.Cp o)))≤
      (budK (pairWords x (List.replicate (H x) true))).length

/-- The actual registers of `constructW`'s program fit the evaluation budget `budE`. -/
def EvalFitG (constructW budE : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o → ∀nodes : List Node,
    CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets →
    ratSize (Con.squeezeOf (Con.schedule H x).k)≤(budE (pairWords x (List.replicate (H x) true))).length ∧
    NodesFit (budE (pairWords x (List.replicate (H x) true))) nodes
      (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)

/-! ## The core program with generic budgets -/

namespace CorePieces

variable (P : CorePieces) (budK budE : W → W)

def kUG (a : W) : W := unaryClampW (pairWords (P.kW a) (budK a))
def sWG (a : W) : W := squeezeW (P.kUG budK a)
def vertsG (a : W) : W :=
  P.pointsValW (pairWords (budE a) (pairWords (P.cwW a) (pairWords (P.sWG budK a)
    (P.vertW (pairWords (P.nW a) (P.cwW a))))))
def facesG (a : W) : W :=
  P.sortW (P.recordsValW (pairWords (budE a) (pairWords (P.cwW a) (pairWords (P.sWG budK a)
    (P.labelsW (P.unaryN a))))))

end CorePieces

/-- **The registered core program** with budget programs `budK`, `budE`. -/
def coreWOfG (P : CorePieces) (budK budE : W → W) (a : W) : W :=
  pairWords (P.vertsG budK budE a) (P.facesG budK budE a)

theorem coreWOfG_polyTime (P : CorePieces) (budK budE : W → W) (h : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) : PolyTime (coreWOfG P budK budE) := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := h
  have pw := fun (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) => pairWith_polyTime f g hf hg
  have hn : PolyTime P.nW :=
    polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have ht : PolyTime P.tW :=
    polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have hcw : PolyTime P.cwW := hcon
  have ha : PolyTime P.aW :=
    polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=P.certW) hcert hcw)
  have ha0 : PolyTime P.a0W :=
    polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=P.certW) hcert hcw)
  have hcc : PolyTime (fun a => P.cpcvW (pairWords (P.nW a) (P.cwW a))) :=
    polyTime_comp (g:=P.cpcvW) hcpcv (pw _ _ hn hcw)
  have hcp : PolyTime P.cpW := polyTime_comp (g:=firstWord) firstWord_polyTime hcc
  have hcv : PolyTime P.cvW := polyTime_comp (g:=secondWord) secondWord_polyTime hcc
  have hh : PolyTime (fun a => lenW (secondWord a)) :=
    polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime
  have hk : PolyTime P.kW :=
    polyTime_comp (g:=P.sqW) hsq (pw _ _ hn (pw _ _ ht (pw _ _ hh (pw _ _ ha (pw _ _ ha0 (pw _ _ hcv hcp))))))
  have hku : PolyTime (P.kUG budK) :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hk hK)
  have hs : PolyTime (P.sWG budK) := polyTime_comp (g:=squeezeW) squeezeW_polyTime hku
  have hun : PolyTime P.unaryN :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hn
      (polyTime_comp (g:=budgetW 12 0) (budgetW_polyTime 12 0) firstWord_polyTime))
  have hv : PolyTime (P.vertsG budK budE) :=
    polyTime_comp (g:=P.pointsValW) hpts (pw _ _ hE (pw _ _ hcw (pw _ _ hs
      (polyTime_comp (g:=P.vertW) hvert (pw _ _ hn hcw)))))
  have hf : PolyTime (P.facesG budK budE) :=
    polyTime_comp (g:=P.sortW) hsort (polyTime_comp (g:=P.recordsValW) hrec (pw _ _ hE (pw _ _ hcw
      (pw _ _ hs (polyTime_comp (g:=P.labelsW) hlab hun)))))
  exact pw _ _ hv hf

/-- **`CoreSpec` of the core program with generic budget programs**. -/
theorem coreWOfG_spec (P : CorePieces) (budK budE : W → W) (H : W → Nat) (hs : P.AllSpecs' H)
    (hk : KBoundG budK H) (hfit : EvalFitG P.constructW budE H) : CoreSpec (coreWOfG P budK budE) H := by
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
  generalize ha : pairWords x (List.replicate (H x) true)=a
  rw [ha] at hfit'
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
  have hcwa : P.cwW a=P.constructW a := rfl
  -- certificate
  obtain ⟨aw,a0w,hcer,hav,ha0v⟩ := hcert _ nodes _ p.certificate hcw hcheck
  have hA : P.aW a=aw := by simp [CorePieces.aW,hcwa,hcer]
  have hA0 : P.a0W a=a0w := by simp [CorePieces.a0W,hcwa,hcer]
  -- Cp, Cv
  have hnv' : value nw=Con.nOf p := by rw [hnv,hn]
  obtain ⟨cpw,cvw,hcc,hcpv,hcvv⟩ := hcpcv p nw _ nodes hnv' hcw
  have hCp : P.cpW a=cpw := by simp [CorePieces.cpW,hN,hcwa,hcc]
  have hCv : P.cvW a=cvw := by simp [CorePieces.cvW,hN,hcwa,hcc]
  -- squeeze power
  have hkv : value (P.kW a)=(Con.schedule H x).k := by
    rw [hkeq]
    simp only [CorePieces.kW,hN,hT,hA,hA0,hCp,hCv,hsa]
    rw [hsq]
    simp only [lenW_value,List.length_replicate,hnv,htv,hav,ha0v,hcpv,hcvv]
  have hkb := hk x src hx p ho
  rw [ha,← hkeq] at hkb
  have hkU : P.kUG budK a=List.replicate (Con.schedule H x).k true := by
    have hm : min (Con.schedule H x).k (budK a).length=(Con.schedule H x).k := Nat.min_eq_left hkb
    rw [CorePieces.kUG,unaryClampW_spec,hkv,hm]
  have hsw : Represents (P.sWG budK a) (Con.squeezeOf (Con.schedule H x).k) := by
    show Represents (squeezeW (P.kUG budK a)) _
    rw [hkU]
    simpa using squeezeW_represents (List.replicate (Con.schedule H x).k true)
  -- vertices
  obtain ⟨pws,hvw,hplen,hpr⟩ := hvert p nw _ nodes hnv' hcw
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
  have hverts : P.vertsG budK budE a=encodeList vws := by
    simp only [CorePieces.vertsG,hN,hcwa,hvw]; exact hvv
  -- faces
  have hun : P.unaryN a=List.replicate (srcN x) true := by
    have hm : min (srcN x) (12*x.length+0)=srcN x := Nat.min_eq_left (by have := srcN_le hx; omega)
    rw [CorePieces.unaryN,hN,hfa,unaryClampW_spec,budgetW_spec,List.length_replicate,hnv,hm]
  obtain ⟨lws,hlw,hlrel⟩ := hlab (srcN x)
  obtain ⟨rws,hrw,hrrel⟩ := hrec (budE a) _ nodes _ _ _ lws _ hcw hsw hfs hfn hlrel
  rw [← hlabels] at hrrel
  obtain ⟨ws',hsw',hsrel⟩ := hsort rws _ hrrel
  have hfaces : P.facesG budK budE a=encodeList ws' := by
    simp only [CorePieces.facesG,hun,hcwa,hlw,hrw,hsw']
  rw [hbody]
  refine ⟨vws,ws',?_,?_,?_⟩
  · simp only [coreWOfG,hverts,hfaces]
  · have e : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)).map
        (physAt (Con.squeezeOf (Con.schedule H x).k))=
        (List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)) := by
      rw [List.map_map]; rfl
    show ListRel RepresentsPoint vws
      ((List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)))
    rw [← e]; exact hvrel
  · simpa [Con.physicalBodyAt,Con.records] using hsrel


/-! ## KBound from the quadratic size bound -/

/-- `Con.SizeBoundsQuadStatement` with fixed constants, at a fixed height function. -/
def SizeFitQ (cS dS : Nat) (H : W → Nat) : Prop :=
  ∀x src o, BinarySource.parse x=some src → Con.reference H x=some o →
    o.certificate.error+o.certificate.domain+Con.Cv o≤cS*(x.length+H x)^2+dS

theorem sizeFitQ_of_statement (h : Con.SizeBoundsQuadStatement) : ∃cS dS, ∀H, SizeFitQ cS dS H := by
  obtain ⟨c,d,hcd⟩ := h
  exact ⟨c,d,fun H x src o hx ho => hcd x src o H hx ho⟩

theorem kBoundQ_of (c d cS dS cT dT : Nat) (H : W → Nat) (hq : SqueezeBound c d)
    (hs : SizeFitQ cS dS H) (ht : TBitBound cT dT) :
    KBoundG (quadW (c*(13+cT+2*cS)) (c*(dT+2*dS)+d)) H := by
  intro x src hx o ho
  have h1 := hq (srcN x) (srcT x) (H x) o.certificate.error o.certificate.domain (Con.Cv o) (Con.Cp o)
  have hN := srcN_le hx
  have hT := ht x src hx
  have hS := hs x src o hx ho
  have hCp := Con.Cp_le_Cv o
  rw [quadW_spec,List.length_replicate]
  generalize hal : (pairWords x (List.replicate (H x) true)).length=a
  have ha : a=2*x.length+1+H x := by
    rw [← hal,Complexity.pairWords_length,List.length_replicate]
  have hxa : x.length+H x≤a := by omega
  have hsq : (x.length+H x)^2≤a*a := by rw [Nat.pow_two]; exact Nat.mul_le_mul hxa hxa
  have ha1 : a≤a*a := Nat.le_mul_self a
  have e1 : cT*x.length≤cT*(a*a) := Nat.mul_le_mul_left _ (by omega)
  have e2 : cS*(x.length+H x)^2≤cS*(a*a) := Nat.mul_le_mul_left _ hsq
  have hin : srcN x+SectionB.FiniteSchedule.bitLength (srcT x)+H x+o.certificate.error+
      o.certificate.domain+Con.Cv o+Con.Cp o≤13*(a*a)+cT*(a*a)+2*(cS*(a*a))+(dT+2*dS) := by omega
  have h2 := Nat.mul_le_mul_left c hin
  have e3 : c*(13*(a*a)+cT*(a*a)+2*(cS*(a*a))+(dT+2*dS))=c*(13+cT+2*cS)*(a*a)+c*(dT+2*dS) := by
    rw [Nat.mul_assoc c,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
    simp only [Nat.mul_add]
  omega

theorem kBoundQ_exists (c d cT dT : Nat) (H : W → Nat) (hq : SqueezeBound c d)
    (hs : Con.SizeBoundsQuadStatement) (ht : TBitBound cT dT) : ∃cB dB, KBoundG (quadW cB dB) H := by
  obtain ⟨cS,dS,hf⟩ := sizeFitQ_of_statement hs
  exact ⟨_,_,kBoundQ_of c d cS dS cT dT H hq (hf H) ht⟩

/-! ## The constructor at HGT's height (generic budgets) -/

def bodyWG (P : CorePieces) (budK budE : W → W) : W → W :=
  bodyWOf 528 1413866 Ext.heightW (coreWOfG P budK budE)

theorem bodyWG_polyTime (P : CorePieces) (budK budE : W → W) (h : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) : PolyTime (bodyWG P budK budE) :=
  bodyWOf_polyTime _ _ _ _ Ext.heightW_polyTime (coreWOfG_polyTime P budK budE h hK hE)

theorem bodyWG_meaning (P : CorePieces) (budK budE : W → W) (hs : P.AllSpecs' Ext.coeffHeight)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG P.constructW budE Ext.coeffHeight) :
    BodyMeaning (bodyWG P budK budE) encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyW_meaning_con 528 1413866 Ext.heightW (coreWOfG P budK budE) Ext.coeffHeight
    (fun x _ _ => Ext.heightW_value_all x) (fun x _ _ => Ext.coeffHeight_le_linear x)
    (coreWOfG_spec P budK budE Ext.coeffHeight hs hk hfit)

/-- **REG's three obligations of `Interface.reduction_from_contract`** (generic budgets). -/
theorem reg_contractG (P : CorePieces) (budK budE : W → W) (hp : P.AllPolyTime)
    (hK : PolyTime budK) (hE : PolyTime budE) (hs : P.AllSpecs' Ext.coeffHeight)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG P.constructW budE Ext.coeffHeight) :
    PolyTime (bodyWG P budK budE) ∧ EncodeSpec encodeData ∧
      BodyMeaning (bodyWG P budK budE) encodeData (Con.bodyData Ext.coeffHeight) :=
  ⟨bodyWG_polyTime P budK budE hp hK hE,encodeData_spec,bodyWG_meaning P budK budE hs hk hfit⟩

end ConvexUnfolding.SectionI.Reg
