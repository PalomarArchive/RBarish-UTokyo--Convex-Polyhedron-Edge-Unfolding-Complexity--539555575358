module

public import ConvexUnfolding.Nets.Registered.AnnW
public import ConvexUnfolding.Machines.Verifier.EdgeLabelSort

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `LiteralBodyCertificate.checkBody` on circuit-body words

Module `ConvexUnfolding.Nets.Registered.Cert`, namespace `ConvexUnfolding.SectionI.Reg2`.

Proved (every `PolyTime` is the unchanged `Complexity.PolyTime`, on every input word):

* `annsW`, the registered SSA annotator: on `pairWords B circuitWord` it runs the SSA program
  instruction by instruction (`foldWord`, guarded step), storing for every register the canonical
  annotation word `annW` (`ConvexUnfolding.Nets.Registered.AnnW`). `annsW_spec`: under `AnnFit B nodes` it returns exactly
  `encodeList (nodes.map (fun n => annW n.annotation))` — the annotations computed by the unchanged
  `CircuitProgram.run`. `annsW_polyTime` is unconditional.
* the per-facet checks (`errF`, `domF`): the error and domain contributions of the nine coordinate
  circuits, the three normal circuits and the two sign circuits (`physicalArea f`, computed from the
  seven corner/normal register annotations by the inherited annotation operations, and `normal.z`);
* `certW` with `certW_polyTime` and **`certW_spec : CertWSpec' certW`** (`ConvexUnfolding.Nets.Registered.Specs`):
  if `CircuitsRep w nodes fs`, `AnnFit B nodes` and `checkBody fs = some cert`, then
  `certW (pairWords B w) = pairWords aw a0w` with `value aw = cert.error`, `value a0w = cert.domain`.

The size condition `AnnFit B nodes` is exactly: for every register `n` of `run [] p`,
`annSize n.annotation ≤ |B|` (canonical binary sizes of the jet value and slope, the three majorant
exponents and the domain). Nothing else is assumed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList foldWord foldWord_spec foldWord_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionG.EdgeWordTools (guardWord guardWord_polyTime guardWord_length guardWord_eq
  encodeList_append)
open ConvexUnfolding.SectionG.EdgeLabelSort (eqLab eqLab_pair eqLab_polyTime)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.AnalyticCircuit (Annotation Majorants signDomain annotate)
open ConvexUnfolding.SectionC.CircuitProgram (Node Instruction)
open ConvexUnfolding.SectionC.LiteralBodyCertificate (checkBody checkDomains physicalArea Certificate normals
  signs)
open ConvexUnfolding.SectionC.AnnotatedFiniteFamily (checkCoordinates checkCoordinate checkSigns checkSign
  secondExponent)
open ConvexUnfolding.SectionI.Reg (ListRel natBits natBits_value mapWith mapWith_spec mapWith_polyTime
  budgetW budgetW_spec budgetW_polyTime InstrRep IdxRep PointRep FacetRep CircuitsRep)
open ConvexUnfolding.SectionI.Reg4 (lookW lookW_spec lookW_polyTime snocW snocW_spec snocW_polyTime)

/-! ## The SSA annotator -/

/-- The canonical annotation word of a node. -/
def annOf (n : Node) : W := annW n.annotation

def tblOf : W → W := firstWord
def insOf : W → W := fun w => secondWord (secondWord w)
def tagOf : W → W := fun w => firstWord (insOf w)
def opsOf : W → W := fun w => secondWord (insOf w)
def lk (p : W → W) : W → W := fun w => lookW (pairWords (tblOf w) (p w))
def tagIs (k : Nat) : W → W := fun w => eqLab (pairWords (tagOf w) (natBits k))

/-- The annotation word of the next register (dispatch on the tag). -/
def newAnn : W → W :=
  condWord (tagIs 0) (fun w => annConstW (opsOf w))
    (condWord (tagIs 1) annParamW
      (condWord (tagIs 2) (fun w => annNegW (lk opsOf w))
        (condWord (tagIs 3) (fun w => annAddW (pairWords (lk (fun w => firstWord (opsOf w)) w)
            (lk (fun w => secondWord (opsOf w)) w)))
          (condWord (tagIs 4) (fun w => annMulW (pairWords (lk (fun w => firstWord (opsOf w)) w)
              (lk (fun w => secondWord (opsOf w)) w)))
            (fun w => annInvW (lk opsOf w))))))

/-- One SSA round on `pairWords table (pairWords B instr)`. -/
def annStep : W → W := fun w => snocW (pairWords (tblOf w) (newAnn w))
/-- Guard bound: length `30*|element| + 30 + |table|`. -/
def annBnd : W → W := fun w => appendWord (pairWith (fun w => budgetW 30 30 (secondWord w)) firstWord w)
def annStepG : W → W := guardWord annStep annBnd firstWord

theorem newAnn_polyTime : PolyTime newAnn := by
  have hins : PolyTime insOf := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have htag : PolyTime tagOf := polyTime_comp (g:=firstWord) firstWord_polyTime hins
  have hops : PolyTime opsOf := polyTime_comp (g:=secondWord) secondWord_polyTime hins
  have ht : ∀k, PolyTime (tagIs k) := fun k => polyTime_comp (g:=eqLab) eqLab_polyTime
    (pairWith_polyTime _ _ htag (constWord_polyTime _))
  have hlk : ∀p : W → W, PolyTime p → PolyTime (lk p) := fun p hp =>
    polyTime_comp (g:=lookW) lookW_polyTime (pairWith_polyTime _ _ firstWord_polyTime hp)
  have hl1 := hlk _ (polyTime_comp (g:=firstWord) firstWord_polyTime hops)
  have hl2 := hlk _ (polyTime_comp (g:=secondWord) secondWord_polyTime hops)
  exact condWord_polyTime _ _ _ (ht 0) (polyTime_comp (g:=annConstW) annConstW_polyTime hops)
    (condWord_polyTime _ _ _ (ht 1) annParamW_polyTime
      (condWord_polyTime _ _ _ (ht 2) (polyTime_comp (g:=annNegW) annNegW_polyTime (hlk _ hops))
        (condWord_polyTime _ _ _ (ht 3) (polyTime_comp (g:=annAddW) annAddW_polyTime (pairWith_polyTime _ _ hl1 hl2))
          (condWord_polyTime _ _ _ (ht 4) (polyTime_comp (g:=annMulW) annMulW_polyTime (pairWith_polyTime _ _ hl1 hl2))
            (polyTime_comp (g:=annInvW) annInvW_polyTime (hlk _ hops))))))

theorem annStepG_polyTime : PolyTime annStepG :=
  guardWord_polyTime _ _ _ (polyTime_comp (g:=snocW) snocW_polyTime (pairWith_polyTime _ _ firstWord_polyTime
    newAnn_polyTime)) (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=budgetW 30 30) (budgetW_polyTime 30 30) secondWord_polyTime) firstWord_polyTime))
    firstWord_polyTime

theorem tag_test (k j : Nat) (L B o : W) :
    tagIs j (pairWords L (pairWords B (pairWords (natBits k) o)))=[decide (k=j)] := by
  simp [tagIs,tagOf,insOf,eqLab_pair,natBits_value]

theorem look_env (env : List Node) (B iw aw : W) (m : Node) (h : env[value aw]?=some m) (p : W → W)
    (hp : p (pairWords (encodeList (env.map annOf)) (pairWords B iw))=aw) :
    lk p (pairWords (encodeList (env.map annOf)) (pairWords B iw))=annOf m := by
  simp only [lk,tblOf,firstWord_pair,hp]
  exact lookW_spec _ aw _ (by simp [h])

/-- The unguarded round computes the annotation of the next node, exactly. -/
theorem newAnn_spec (env : List Node) (B iw : W) (i : Instruction) (n : Node) (hi : InstrRep iw i)
    (hn : SectionC.CircuitProgram.instruction env i=some n) :
    newAnn (pairWords (encodeList (env.map annOf)) (pairWords B iw))=annOf n := by
  cases i with
  | constant q =>
    obtain ⟨r,rfl,hr⟩ := hi
    cases Option.some.inj hn
    simp only [newAnn,condWord_spec,tag_test,decide_true,List.headD_cons,ite_true,opsOf,insOf,
      secondWord_pair]
    exact annConstW_spec hr
  | parameter =>
    rw [hi] at *
    cases Option.some.inj hn
    simp only [newAnn,condWord_spec,tag_test,List.headD_cons]
    simp [annParamW,constWord,annOf]
  | negate a =>
    obtain ⟨aw,rfl,ha⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp hn
    cases Option.some.inj h
    simp only [newAnn,condWord_spec,tag_test,List.headD_cons]
    simp only [show decide (2=0)=false from rfl,show decide (2=1)=false from rfl,
      Bool.false_eq_true,ite_false]
    rw [look_env env B _ aw m (by rw [ha]; exact hm) opsOf (by simp [opsOf,insOf])]
    exact annNegW_spec _
  | add a b =>
    obtain ⟨aw,bw,rfl,ha,hb⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨m',hm',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp only [newAnn,condWord_spec,tag_test,List.headD_cons]
    simp only [show decide (3=0)=false from rfl,show decide (3=1)=false from rfl,show decide (3=2)=false from rfl,
      Bool.false_eq_true,ite_false]
    rw [look_env env B _ aw m (by rw [ha]; exact hm) _ (by simp [opsOf,insOf]),
      look_env env B _ bw m' (by rw [hb]; exact hm') _ (by simp [opsOf,insOf])]
    exact annAddW_spec _ _
  | multiply a b =>
    obtain ⟨aw,bw,rfl,ha,hb⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨m',hm',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp only [newAnn,condWord_spec,tag_test,List.headD_cons]
    simp only [show decide (4=0)=false from rfl,show decide (4=1)=false from rfl,show decide (4=2)=false from rfl,
      show decide (4=3)=false from rfl,Bool.false_eq_true,ite_false]
    rw [look_env env B _ aw m (by rw [ha]; exact hm) _ (by simp [opsOf,insOf]),
      look_env env B _ bw m' (by rw [hb]; exact hm') _ (by simp [opsOf,insOf])]
    exact annMulW_spec _ _
  | inverse a =>
    obtain ⟨aw,rfl,ha⟩ := hi
    unfold SectionC.CircuitProgram.instruction at hn
    obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp hn
    split at h
    · cases h
    · cases Option.some.inj h
      simp only [newAnn,condWord_spec,tag_test,List.headD_cons]
      simp only [show decide (5=0)=false from rfl,show decide (5=1)=false from rfl,show decide (5=2)=false from rfl,
        show decide (5=3)=false from rfl,show decide (5=4)=false from rfl,Bool.false_eq_true,ite_false]
      rw [look_env env B _ aw m (by rw [ha]; exact hm) opsOf (by simp [opsOf,insOf])]
      exact annInvW_spec _

theorem annStepG_spec (env : List Node) (B iw : W) (i : Instruction) (n : Node) (hi : InstrRep iw i)
    (hn : SectionC.CircuitProgram.instruction env i=some n) (hfit : annSize n.annotation≤B.length) :
    annStepG (pairWords (encodeList (env.map annOf)) (pairWords B iw))=encodeList ((env++[n]).map annOf) := by
  have e : annStep (pairWords (encodeList (env.map annOf)) (pairWords B iw))=encodeList ((env++[n]).map annOf) := by
    simp only [annStep,tblOf,firstWord_pair,newAnn_spec env B iw i n hi hn,snocW_spec,List.map_append,
      List.map_cons,List.map_nil]
  rw [annStepG,guardWord_eq _ _ _ _ ?_,e]
  rw [e]
  have hl := annW_length n.annotation
  simp only [annBnd,pairWith,appendWord_pair,budgetW_spec,firstWord_pair,secondWord_pair,List.length_append,
    List.length_replicate,List.map_append,encodeList_append,List.map_cons,List.map_nil,encodeList,
    Complexity.pairWords_length,List.length_nil,annOf]
  have : 2*(annW n.annotation).length+1≤30*(2*B.length+1+iw.length)+30 := by omega
  omega

theorem run_prefix : ∀(p : List Instruction) (env out : List Node), SectionC.CircuitProgram.run env p=some out →
    ∀x, x∈env → x∈out := by
  intro p
  induction p with
  | nil => intro env out h x hx; cases Option.some.inj h; exact hx
  | cons i is ih =>
    intro env out h x hx
    unfold SectionC.CircuitProgram.run at h
    obtain ⟨n,_,hr⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ hr x (List.mem_append_left _ hx)

theorem annFold (B : W) : ∀{ws : List W} {p : List Instruction}, ListRel InstrRep ws p →
    ∀(env out : List Node), SectionC.CircuitProgram.run env p=some out →
    (∀n, n∈out → annSize n.annotation≤B.length) →
    (ws.map (fun x => pairWords B x)).foldl (fun a x => annStepG (pairWords a x)) (encodeList (env.map annOf))=
      encodeList (out.map annOf) := by
  intro ws p h
  induction h with
  | nil => intro env out hr _; cases Option.some.inj hr; rfl
  | cons hi _ ih =>
    intro env out hr hfit
    unfold SectionC.CircuitProgram.run at hr
    obtain ⟨n,hn,hr'⟩ := Option.bind_eq_some_iff.mp hr
    rw [List.map_cons,List.foldl_cons,annStepG_spec env B _ _ n hi hn
      (hfit n (run_prefix _ _ _ hr' n (by simp)))]
    exact ih (env++[n]) out hr' hfit

/-- **Registered SSA annotator** on `pairWords B circuitWord`. -/
def annsW : W → W := fun w =>
  foldWord annStepG (pairWords [] (mapWith (fun x => x) (pairWords (firstWord w) (firstWord (secondWord w)))))

theorem annsW_polyTime : PolyTime annsW := by
  have hf := foldWord_polyTime annStepG annStepG_polyTime 30 30 (fun acc x => by
    show (guardWord annStep annBnd firstWord (pairWords acc x)).length≤_
    have := guardWord_length annStep annBnd firstWord (pairWords acc x)
    simp only [annBnd,pairWith,appendWord_pair,budgetW_spec,firstWord_pair,secondWord_pair,List.length_append,
      List.length_replicate] at this
    omega)
  exact polyTime_comp (g:=foldWord annStepG) hf (pair_const_polyTime [] _
    (polyTime_comp (g:=mapWith (fun x => x)) (mapWith_polyTime _ polyTime_id)
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime))))

theorem annFit_mem {B : W} {nodes : List Node} (h : AnnFit B nodes) : ∀n, n∈nodes → annSize n.annotation≤B.length := by
  intro n hn
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hn
  exact h i n hi

theorem annsW_spec (B pw : W) (fl : W) (p : List Instruction) (nodes : List Node) (hp : Reg.ProgRep pw p)
    (hr : SectionC.CircuitProgram.run [] p=some nodes) (hfit : AnnFit B nodes) :
    annsW (pairWords B (pairWords pw fl))=encodeList (nodes.map annOf) := by
  obtain ⟨ws,rfl,hrel⟩ := hp
  simp only [annsW,firstWord_pair,secondWord_pair,mapWith_spec]
  have e0 : ([] : W)=encodeList (([] : List Node).map annOf) := rfl
  rw [e0,foldWord_spec,annFold B hrel [] nodes hr (annFit_mem hfit)]

/-! ## `checkBody` as maxima -/

/-- A total read of `annotate` (the zero annotation on failure; never used on failure). -/
def annOrZ (e : Expr) : Annotation := (annotate e).getD ⟨⟨0,0⟩,⟨none,none,none⟩,0⟩

theorem annOrZ_of {e : Expr} {a : Annotation} (h : annotate e=some a) : annOrZ e=a := by
  simp [annOrZ,h]

theorem some_of_ite {c : Prop} [Decidable c] {a b : Annotation} (h : (if c then some b else none)=some a) :
    b=a := by
  split at h
  · exact Option.some.inj h
  · cases h

theorem checkCoordinates_max : ∀(cs : List SectionC.AnnotatedFiniteFamily.Coordinate) cc,
    checkCoordinates cs=some cc →
      cc.domain=(cs.map (fun c => (annOrZ c.circuit).domain)).foldr max 0 ∧
      cc.error=(cs.map (fun c => secondExponent (annOrZ c.circuit))).foldr max 0 := by
  intro cs
  induction cs with
  | nil => intro cc h; cases Option.some.inj h; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    intro cc h
    unfold checkCoordinates at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    unfold checkCoordinate at ha
    obtain ⟨b,hb,hc⟩ := Option.bind_eq_some_iff.mp ha
    split at hc
    · cases Option.some.inj hc
      obtain ⟨h1,h2⟩ := ih t ht
      simp only [List.map_cons,List.foldr_cons,annOrZ_of hb,h1,h2]
      refine ⟨?_,?_⟩ <;> first | rfl | trivial
    · cases hc

theorem checkDomains_max : ∀(es : List Expr) k, checkDomains es=some k →
    k=(es.map (fun e => (annOrZ e).domain)).foldr max 0 := by
  intro es
  induction es with
  | nil => intro k h; cases Option.some.inj h; rfl
  | cons e es ih =>
    intro k h
    unfold checkDomains at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp only [List.map_cons,List.foldr_cons,annOrZ_of ha,ih t ht]

theorem checkSigns_max : ∀(ss : List SectionC.AnnotatedFiniteFamily.SignCondition) k, checkSigns ss=some k →
    k=(ss.map (fun s => signDomain (annOrZ s.circuit))).foldr max 0 ∧ ∀s, s∈ss → (annotate s.circuit).isSome := by
  intro ss
  induction ss with
  | nil => intro k h; cases Option.some.inj h; exact ⟨rfl,by simp⟩
  | cons s ss ih =>
    intro k h
    unfold checkSigns at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    unfold checkSign at ha
    obtain ⟨b,hb,hc⟩ := Option.bind_eq_some_iff.mp ha
    have hab := some_of_ite hc
    subst hab
    obtain ⟨h1,h2⟩ := ih t ht
    refine ⟨by simp only [List.map_cons,List.foldr_cons,annOrZ_of hb,h1],?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    · simp [hb]
    · exact h2 x hx

theorem foldr_max_init (l : List Nat) (t : Nat) : l.foldr max t=max (l.foldr max 0) t := by
  induction l with
  | nil => show t=max 0 t; omega
  | cons y ys ih => simp only [List.foldr_cons,ih]; omega

theorem foldr_max_flatMap {α : Type} (l : List α) (g : α → List Nat) :
    (l.flatMap g).foldr max 0=(l.map (fun x => (g x).foldr max 0)).foldr max 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.foldr_append,foldr_max_init,ih]; rfl

theorem foldr_max_map2 {α : Type} (l : List α) (a b : α → Nat) :
    max ((l.map a).foldr max 0) ((l.map b).foldr max 0)=(l.map (fun x => max (a x) (b x))).foldr max 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.foldr_cons,← ih]; omega

/-! ## Per-facet contributions -/

theorem physicalArea_eq (f : SectionC.LiteralStellarBirth.EFacet) :
    physicalArea f=Expr.mul (Expr.add (Expr.mul (Expr.add f.p1.x (Expr.neg f.p0.x)) (Expr.add f.p2.y (Expr.neg f.p0.y)))
      (Expr.neg (Expr.mul (Expr.add f.p1.y (Expr.neg f.p0.y)) (Expr.add f.p2.x (Expr.neg f.p0.x)))))
      (Expr.inv (Expr.mul (Expr.const ((2:Nat):Rat)) f.normal.z)) := rfl

theorem ann_neg {e : Expr} {a : Annotation} (h : annotate e=some a) : annotate (.neg e)=some a.neg := by
  unfold annotate; rw [h]; rfl
theorem ann_add {e g : Expr} {a b : Annotation} (h : annotate e=some a) (h' : annotate g=some b) :
    annotate (.add e g)=some (a.add b) := by
  unfold annotate; rw [h,h']; rfl
theorem ann_mul {e g : Expr} {a b : Annotation} (h : annotate e=some a) (h' : annotate g=some b) :
    annotate (.mul e g)=some (a.mul b) := by
  unfold annotate; rw [h,h']; rfl
theorem ann_const (q : Rat) : annotate (.const q)=some (Annotation.constant q) := by unfold annotate; rfl
theorem ann_mul_inv {e g : Expr} {a b z : Annotation} (h : annotate e=some a) (h' : annotate g=some b)
    (hz : annotate (.mul e (.inv g))=some z) : z=a.mul b.inv := by
  unfold annotate at hz
  rw [h] at hz
  unfold annotate at hz
  rw [h'] at hz
  by_cases h0 : b.jet.value=0
  · simp [h0] at hz
  · simp [h0] at hz
    exact hz.symm

/-- The annotation of `physicalArea f` from the seven corner/normal annotations. -/
def areaAnn (a0x a0y a1x a1y a2x a2y anz : Annotation) : Annotation :=
  ((a1x.add a0x.neg).mul (a2y.add a0y.neg)).add (((a1y.add a0y.neg).mul (a2x.add a0x.neg)).neg) |>.mul
    ((Annotation.constant ((2:Nat):Rat)).mul anz).inv

theorem area_annOrZ (f : SectionC.LiteralStellarBirth.EFacet) (a0x a0y a1x a1y a2x a2y anz : Annotation)
    (h0x : annotate f.p0.x=some a0x) (h0y : annotate f.p0.y=some a0y) (h1x : annotate f.p1.x=some a1x)
    (h1y : annotate f.p1.y=some a1y) (h2x : annotate f.p2.x=some a2x) (h2y : annotate f.p2.y=some a2y)
    (hnz : annotate f.normal.z=some anz) (hs : (annotate (physicalArea f)).isSome) :
    annOrZ (physicalArea f)=areaAnn a0x a0y a1x a1y a2x a2y anz := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
  rw [annOrZ_of hz]
  rw [physicalArea_eq] at hz
  exact ann_mul_inv (ann_add (ann_mul (ann_add h1x (ann_neg h0x)) (ann_add h2y (ann_neg h0y)))
    (ann_neg (ann_mul (ann_add h1y (ann_neg h0y)) (ann_add h2x (ann_neg h0x)))))
    (ann_mul (ann_const _) hnz) hz

/-! ### Registered per-facet programs on `pairWords table facetWord` -/

def fP0 : W → W := fun w => firstWord (secondWord w)
def fP1 : W → W := fun w => firstWord (secondWord (secondWord w))
def fP2 : W → W := fun w => firstWord (secondWord (secondWord (secondWord w)))
def fPn : W → W := fun w => secondWord (secondWord (secondWord (secondWord w)))
def cX (p : W → W) : W → W := fun w => firstWord (p w)
def cY (p : W → W) : W → W := fun w => firstWord (secondWord (p w))
def cZ (p : W → W) : W → W := fun w => secondWord (secondWord (p w))
/-- The annotation word of a register given by an index program. -/
def aw (ix : W → W) : W → W := fun w => lookW (pairWords (firstWord w) (ix w))

theorem fP_polyTime : PolyTime fP0 ∧ PolyTime fP1 ∧ PolyTime fP2 ∧ PolyTime fPn := by
  have s1 := secondWord_polyTime
  have f1 := firstWord_polyTime
  have s2 := polyTime_comp (g:=secondWord) s1 s1
  have s3 := polyTime_comp (g:=secondWord) s1 s2
  have s4 := polyTime_comp (g:=secondWord) s1 s3
  exact ⟨polyTime_comp (g:=firstWord) f1 s1,polyTime_comp (g:=firstWord) f1 s2,polyTime_comp (g:=firstWord) f1 s3,s4⟩
theorem cXYZ_polyTime {p : W → W} (hp : PolyTime p) : PolyTime (cX p) ∧ PolyTime (cY p) ∧ PolyTime (cZ p) :=
  ⟨polyTime_comp (g:=firstWord) firstWord_polyTime hp,
   polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime hp),
   polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime hp)⟩
theorem aw_polyTime {ix : W → W} (h : PolyTime ix) : PolyTime (aw ix) :=
  polyTime_comp (g:=lookW) lookW_polyTime (pairWith_polyTime _ _ firstWord_polyTime h)

/-- Maximum of the values of a list of programs (right fold, `0` at the end). -/
def maxL : List (W → W) → W → W
  | [] => cstW 0
  | f::fs => maxW f (maxL fs)

theorem maxL_value (fs : List (W → W)) (w : W) : value (maxL fs w)=(fs.map (fun f => value (f w))).foldr max 0 := by
  induction fs with
  | nil => simp [maxL]
  | cons f fs ih => simp [maxL,ih]

theorem maxL_polyTime : ∀(fs : List (W → W)), (∀f, f∈fs → PolyTime f) → PolyTime (maxL fs) := by
  intro fs
  induction fs with
  | nil => intro _; exact cstW_polyTime 0
  | cons f fs ih => intro h; exact maxW_polyTime (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

def coordIdx : List (W → W) :=
  [cX fP0,cY fP0,cZ fP0,cX fP1,cY fP1,cZ fP1,cX fP2,cY fP2,cZ fP2]

/-- The area annotation word, computed on the register annotation words. -/
def areaW : W → W := fun w =>
  annMulW (pairWords
    (annAddW (pairWords
      (annMulW (pairWords (annAddW (pairWords (aw (cX fP1) w) (annNegW (aw (cX fP0) w))))
        (annAddW (pairWords (aw (cY fP2) w) (annNegW (aw (cY fP0) w))))))
      (annNegW (annMulW (pairWords (annAddW (pairWords (aw (cY fP1) w) (annNegW (aw (cY fP0) w))))
        (annAddW (pairWords (aw (cX fP2) w) (annNegW (aw (cX fP0) w)))))))))
    (annInvW (annMulW (pairWords (annW (Annotation.constant ((2:Nat):Rat))) (aw (cZ fPn) w)))))

/-- Error contribution of one facet. -/
def errF : W → W := maxL (coordIdx.map (fun ix => fun w => secondExpW (aw ix w)))
/-- Domain contribution of one facet. -/
def domF : W → W :=
  maxW (maxL (coordIdx.map (fun ix => fun w => pDm (aw ix w))))
    (maxW (maxL [fun w => pDm (aw (cX fPn) w),fun w => pDm (aw (cY fPn) w),fun w => pDm (aw (cZ fPn) w)])
      (maxL [fun w => signDomW (areaW w),fun w => signDomW (aw (cZ fPn) w)]))

theorem areaW_polyTime : PolyTime areaW := by
  obtain ⟨h0,h1,h2,hn⟩ := fP_polyTime
  have a : ∀ix : W → W, PolyTime ix → PolyTime (aw ix) := fun _ h => aw_polyTime h
  have x0 := a _ (cXYZ_polyTime h0).1
  have y0 := a _ (cXYZ_polyTime h0).2.1
  have x1 := a _ (cXYZ_polyTime h1).1
  have y1 := a _ (cXYZ_polyTime h1).2.1
  have x2 := a _ (cXYZ_polyTime h2).1
  have y2 := a _ (cXYZ_polyTime h2).2.1
  have zn := a _ (cXYZ_polyTime hn).2.2
  have ng : ∀f : W → W, PolyTime f → PolyTime (fun w => annNegW (f w)) :=
    fun f hf => polyTime_comp (g:=annNegW) annNegW_polyTime hf
  have ad : ∀f g : W → W, PolyTime f → PolyTime g → PolyTime (fun w => annAddW (pairWords (f w) (g w))) :=
    fun f g hf hg => polyTime_comp (g:=annAddW) annAddW_polyTime (pairWith_polyTime _ _ hf hg)
  have mu : ∀f g : W → W, PolyTime f → PolyTime g → PolyTime (fun w => annMulW (pairWords (f w) (g w))) :=
    fun f g hf hg => polyTime_comp (g:=annMulW) annMulW_polyTime (pairWith_polyTime _ _ hf hg)
  exact mu _ _ (ad _ _ (mu _ _ (ad _ _ x1 (ng _ x0)) (ad _ _ y2 (ng _ y0)))
      (ng _ (mu _ _ (ad _ _ y1 (ng _ y0)) (ad _ _ x2 (ng _ x0)))))
    (polyTime_comp (g:=annInvW) annInvW_polyTime (mu _ _ (constWord_polyTime _) zn))

theorem coordIdx_polyTime : ∀ix, ix∈coordIdx → PolyTime ix := by
  obtain ⟨h0,h1,h2,_⟩ := fP_polyTime
  intro ix hix
  simp only [coordIdx,List.mem_cons,List.not_mem_nil,or_false] at hix
  rcases hix with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact (cXYZ_polyTime h0).1 | exact (cXYZ_polyTime h0).2.1 | exact (cXYZ_polyTime h0).2.2
    | exact (cXYZ_polyTime h1).1 | exact (cXYZ_polyTime h1).2.1 | exact (cXYZ_polyTime h1).2.2
    | exact (cXYZ_polyTime h2).1 | exact (cXYZ_polyTime h2).2.1 | exact (cXYZ_polyTime h2).2.2

theorem errF_polyTime : PolyTime errF :=
  maxL_polyTime _ (fun f hf => by
    obtain ⟨ix,hix,rfl⟩ := List.mem_map.mp hf
    exact polyTime_comp (g:=secondExpW) secondExpW_polyTime (aw_polyTime (coordIdx_polyTime ix hix)))

theorem domF_polyTime : PolyTime domF := by
  obtain ⟨_,_,_,hn⟩ := fP_polyTime
  have hd : ∀ix : W → W, PolyTime ix → PolyTime (fun w => pDm (aw ix w)) :=
    fun ix h => polyTime_comp (g:=pDm) pDm_polyTime (aw_polyTime h)
  refine maxW_polyTime (maxL_polyTime _ (fun f hf => ?_)) (maxW_polyTime (maxL_polyTime _ (fun f hf => ?_))
    (maxL_polyTime _ (fun f hf => ?_)))
  · obtain ⟨ix,hix,rfl⟩ := List.mem_map.mp hf
    exact hd ix (coordIdx_polyTime ix hix)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hd _ (cXYZ_polyTime hn).1
    · exact hd _ (cXYZ_polyTime hn).2.1
    · exact hd _ (cXYZ_polyTime hn).2.2
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact polyTime_comp (g:=signDomW) signDomW_polyTime areaW_polyTime
    · exact polyTime_comp (g:=signDomW) signDomW_polyTime (aw_polyTime (cXYZ_polyTime hn).2.2)

/-! ### Meaning of the per-facet programs -/

theorem aw_idx (nodes : List Node) (hc : ∀n, n∈nodes → n.Correct) (fw ix : W) (e : Expr)
    (p : W → W) (hp : p (pairWords (encodeList (nodes.map annOf)) fw)=ix) (h : IdxRep nodes ix e) :
    aw p (pairWords (encodeList (nodes.map annOf)) fw)=annW (annOrZ e) ∧ annotate e=some (annOrZ e) := by
  obtain ⟨n,hn,he⟩ := h
  have hcorr : annotate n.expression=some n.annotation := hc n (List.mem_of_getElem? hn)
  rw [he] at hcorr
  refine ⟨?_,by rw [hcorr,annOrZ_of hcorr]⟩
  simp only [aw,firstWord_pair,hp]
  rw [lookW_spec _ ix (annOf n) (by simp [hn]),annOf,annOrZ_of hcorr]

/-- Per facet: the twelve register annotation words and annotate-success facts. -/
theorem facet_regs (nodes : List Node) (hc : ∀n, n∈nodes → n.Correct) (fw : W)
    (f : SectionC.LiteralStellarBirth.EFacet) (hf : FacetRep nodes fw f) :
    (∀(cp : W → W) (q : SectionC.ExprSafety.E3), PointRep nodes (cp (pairWords (encodeList (nodes.map annOf)) fw)) q →
      (aw (cX cp) (pairWords (encodeList (nodes.map annOf)) fw)=annW (annOrZ q.x) ∧ annotate q.x=some (annOrZ q.x)) ∧
      (aw (cY cp) (pairWords (encodeList (nodes.map annOf)) fw)=annW (annOrZ q.y) ∧ annotate q.y=some (annOrZ q.y)) ∧
      (aw (cZ cp) (pairWords (encodeList (nodes.map annOf)) fw)=annW (annOrZ q.z) ∧ annotate q.z=some (annOrZ q.z))) ∧
    PointRep nodes (fP0 (pairWords (encodeList (nodes.map annOf)) fw)) f.p0 ∧ PointRep nodes (fP1 (pairWords (encodeList (nodes.map annOf)) fw)) f.p1 ∧
    PointRep nodes (fP2 (pairWords (encodeList (nodes.map annOf)) fw)) f.p2 ∧ PointRep nodes (fPn (pairWords (encodeList (nodes.map annOf)) fw)) f.normal := by
  obtain ⟨w0,w1,w2,wn,rfl,h0,h1,h2,hn⟩ := hf
  refine ⟨?_,by simpa [fP0] using h0,by simpa [fP1] using h1,by simpa [fP2] using h2,by simpa [fPn] using hn⟩
  intro cp q hq
  obtain ⟨ix,iy,iz,he,hx,hy,hz⟩ := hq
  exact ⟨aw_idx nodes hc _ ix q.x (cX cp) (by simp [cX,he]) hx,
    aw_idx nodes hc _ iy q.y (cY cp) (by simp [cY,he]) hy,
    aw_idx nodes hc _ iz q.z (cZ cp) (by simp [cZ,he]) hz⟩

/-- The per-facet error contribution (`checkCoordinates` restricted to one facet). -/
def coordErr (f : SectionC.LiteralStellarBirth.EFacet) : Nat :=
  ((SectionC.LiteralStellarHistory.coordinates [f]).map (fun c => secondExponent (annOrZ c.circuit))).foldr max 0
def coordDom (f : SectionC.LiteralStellarBirth.EFacet) : Nat :=
  ((SectionC.LiteralStellarHistory.coordinates [f]).map (fun c => (annOrZ c.circuit).domain)).foldr max 0
def normDom (f : SectionC.LiteralStellarBirth.EFacet) : Nat :=
  ((normals [f]).map (fun e => (annOrZ e).domain)).foldr max 0
def signDom (f : SectionC.LiteralStellarBirth.EFacet) : Nat :=
  ((signs [f]).map (fun s => signDomain (annOrZ s.circuit))).foldr max 0

theorem coordinates_eq (fs : List SectionC.LiteralStellarBirth.EFacet) :
    SectionC.LiteralStellarHistory.coordinates fs=fs.flatMap (fun f => SectionC.LiteralStellarHistory.coordinates [f]) := by
  simp [SectionC.LiteralStellarHistory.coordinates]
theorem normals_eq (fs : List SectionC.LiteralStellarBirth.EFacet) : normals fs=fs.flatMap (fun f => normals [f]) := by
  simp [normals]
theorem signs_eq (fs : List SectionC.LiteralStellarBirth.EFacet) : signs fs=fs.flatMap (fun f => signs [f]) := by
  simp [signs]

theorem errF_spec (nodes : List Node) (hc : ∀n, n∈nodes → n.Correct) (fw : W)
    (f : SectionC.LiteralStellarBirth.EFacet) (hf : FacetRep nodes fw f) :
    value (errF (pairWords (encodeList (nodes.map annOf)) fw))=coordErr f := by
  obtain ⟨hp,h0,h1,h2,_⟩ := facet_regs nodes hc fw f hf
  obtain ⟨⟨a0x,_⟩,⟨a0y,_⟩,⟨a0z,_⟩⟩ := hp _ _ h0
  obtain ⟨⟨a1x,_⟩,⟨a1y,_⟩,⟨a1z,_⟩⟩ := hp _ _ h1
  obtain ⟨⟨a2x,_⟩,⟨a2y,_⟩,⟨a2z,_⟩⟩ := hp _ _ h2
  simp only [errF,coordIdx,List.map_cons,List.map_nil,maxL_value,a0x,a0y,a0z,a1x,a1y,a1z,a2x,a2y,a2z,
    secondExpW_spec,coordErr]
  rfl

theorem domF_spec (nodes : List Node) (hc : ∀n, n∈nodes → n.Correct) (fw : W)
    (f : SectionC.LiteralStellarBirth.EFacet) (hf : FacetRep nodes fw f)
    (hs : (annotate (physicalArea f)).isSome) :
    value (domF (pairWords (encodeList (nodes.map annOf)) fw))=max (coordDom f) (max (normDom f) (signDom f)) := by
  obtain ⟨hp,h0,h1,h2,hn⟩ := facet_regs nodes hc fw f hf
  obtain ⟨⟨a0x,e0x⟩,⟨a0y,e0y⟩,⟨a0z,_⟩⟩ := hp _ _ h0
  obtain ⟨⟨a1x,e1x⟩,⟨a1y,e1y⟩,⟨a1z,_⟩⟩ := hp _ _ h1
  obtain ⟨⟨a2x,e2x⟩,⟨a2y,e2y⟩,⟨a2z,_⟩⟩ := hp _ _ h2
  obtain ⟨⟨anx,_⟩,⟨any,_⟩,⟨anz,enz⟩⟩ := hp _ _ hn
  have harea : areaW (pairWords (encodeList (nodes.map annOf)) fw)=annW (annOrZ (physicalArea f)) := by
    rw [area_annOrZ f _ _ _ _ _ _ _ e0x e0y e1x e1y e2x e2y enz hs]
    simp only [areaW,a0x,a0y,a1x,a1y,a2x,a2y,anz,annNegW_spec,annAddW_spec,annMulW_spec,annInvW_spec,areaAnn]
  simp only [domF,coordIdx,List.map_cons,List.map_nil,maxL_value,maxW_value,a0x,a0y,a0z,a1x,a1y,a1z,a2x,a2y,a2z,
    anx,any,anz,harea,domW_spec,signDomW_spec,coordDom,normDom,signDom]
  rfl

/-! ## The registered certificate -/

/-- Error and domain of `checkBody` on `pairWords B circuitWord`. -/
def tabW : W → W := annsW
def flW : W → W := fun w => secondWord (secondWord w)
def errW : W → W := fun w => maxFoldW (mapWith errF (pairWords (tabW w) (flW w)))
def domW : W → W := fun w => maxFoldW (mapWith domF (pairWords (tabW w) (flW w)))

/-- **Registered `checkBody`** (`pairWords A A0`). -/
def certW : W → W := pairWith errW domW

theorem certW_polyTime : PolyTime certW := by
  have hfl : PolyTime flW := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  exact pairWith_polyTime _ _
    (polyTime_comp (g:=maxFoldW) maxFoldW_polyTime (polyTime_comp (g:=mapWith errF) (mapWith_polyTime _ errF_polyTime)
      (pairWith_polyTime _ _ annsW_polyTime hfl)))
    (polyTime_comp (g:=maxFoldW) maxFoldW_polyTime (polyTime_comp (g:=mapWith domF) (mapWith_polyTime _ domF_polyTime)
      (pairWith_polyTime _ _ annsW_polyTime hfl)))

theorem map_value_rel {α : Type} (R : W → α → Prop) (g : W → W) (F : α → Nat)
    (h : ∀w a, R w a → value (g w)=F a) : ∀{ws : List W} {as : List α}, ListRel R ws as →
      (ws.map g).map value=as.map F := by
  intro ws as hr
  induction hr with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons,h _ _ hab,ih]

/-- **`CertWSpec'`** (`ConvexUnfolding.Nets.Registered.Specs`), the accepted budgeted form of `Reg.CertWSpec`. -/
theorem certW_spec : CertWSpec' certW := by
  intro B w nodes fs cert hc hfit hcb
  obtain ⟨p,pw,fws,rfl,hp,hr,hf⟩ := hc
  have hcorr : ∀n, n∈nodes → n.Correct := SectionC.CircuitProgram.run_correct [] p nodes (by simp) hr
  have htab : tabW (pairWords B (pairWords pw (encodeList fws)))=encodeList (nodes.map annOf) :=
    annsW_spec B pw _ p nodes hp hr hfit
  unfold checkBody at hcb
  obtain ⟨cc,hcc,h⟩ := Option.bind_eq_some_iff.mp hcb
  obtain ⟨nd,hnd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sd,hsd,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  obtain ⟨hcd,hce⟩ := checkCoordinates_max _ cc hcc
  have hnd' := checkDomains_max _ nd hnd
  obtain ⟨hsd',hsome⟩ := checkSigns_max _ sd hsd
  have harea : ∀f, f∈fs → (annotate (physicalArea f)).isSome := fun f hfm =>
    hsome ⟨physicalArea f,true⟩ (List.mem_flatMap.mpr ⟨f,hfm,by simp⟩)
  refine ⟨_,_,rfl,?_,?_⟩
  · simp only [errW,flW,secondWord_pair,htab,mapWith_spec,maxFoldW_value]
    rw [map_value_rel (FacetRep nodes) _ coordErr (fun fw f h => errF_spec nodes hcorr fw f h) hf,hce,
      coordinates_eq,List.map_flatMap,foldr_max_flatMap]
    rfl
  · simp only [domW,flW,secondWord_pair,htab,mapWith_spec,maxFoldW_value]
    have hrel : ListRel (fun fw f => FacetRep nodes fw f ∧ f∈fs) fws fs := by
      have : ∀{ws : List W} {as : List SectionC.LiteralStellarBirth.EFacet}, ListRel (FacetRep nodes) ws as →
          (∀f, f∈as → f∈fs) → ListRel (fun fw f => FacetRep nodes fw f ∧ f∈fs) ws as := by
        intro ws as h
        induction h with
        | nil => intro _; exact ListRel.nil
        | cons hab _ ih => intro hm; exact ListRel.cons ⟨hab,hm _ (by simp)⟩ (ih (fun f hf => hm f (by simp [hf])))
      exact this hf (fun f hf => hf)
    rw [map_value_rel _ _ (fun f => max (coordDom f) (max (normDom f) (signDom f)))
      (fun fw f h => domF_spec nodes hcorr fw f h.1 (harea f h.2)) hrel]
    rw [← foldr_max_map2,← foldr_max_map2,hcd,hnd',hsd',coordinates_eq,normals_eq,signs_eq,List.map_flatMap,
      List.map_flatMap,List.map_flatMap,foldr_max_flatMap,foldr_max_flatMap,foldr_max_flatMap]
    rfl

end ConvexUnfolding.SectionI.Reg2
