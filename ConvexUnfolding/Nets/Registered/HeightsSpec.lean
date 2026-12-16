module

public import ConvexUnfolding.Nets.Registered.Heights

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Meaning of the registered source samples and source gradients

Module `ConvexUnfolding.Nets.Registered.HeightsSpec`.

Proved, for every valid source word `x` and every height function `H` (with
`T = srcT x`, `ws = srcWeights x`, `L = compressionBits (H x)`,
`bits = initialBits T |ws| L`):
* **`samplesW_spec`**: `samplesW (pairWords x (1^(H x))) = encodeList sws` with
  `ListRel SampleRep sws (SectionC.SourceConstructor.sourceHeights T L ws bits)`;
* **`sourceGradW_spec`**: `sourceGradW (pairWords x (1^(H x))) = encodeList gws` with
  `ListRel GradRep gws (referenceGradients (rootY,0) (sourceHeights T L ws bits))`;
* **`sourceGradW_first_tail`**: head and tail represent `firstGradient (rootY,0) samples` and
  `tailGradients (rootY,0) samples`, the gradients of `SourceConstructor.sourceFan` at the
  precision used by `BinarySourceAssembly.construct`.
`PolyTime` of `samplesW`, `sourceGradW` is in `ConvexUnfolding.Nets.Registered.Heights` (all inputs).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nonemptyWord nonemptyWord_spec dropWord
  dropWord_spec nthWord nthWord_spec)
open ConvexUnfolding.SectionF.SignedRationalField (productOf productOf_spec differenceOf differenceOf_spec)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents qmul qmul_represents)
open ConvexUnfolding.SectionI.Reg (ListRel lenW lenW_value mapWith catMapW catMapW_spec ratWord
  ratWord_represents shiftW shiftW_spec)
open ConvexUnfolding.SectionI.ReliefSelection.Programs (cst cst_value mulP mulP_value addP addP_value
  divP divP_value encW encW_represents pow2P pow2P_value isqrtW isqrtW_value canonical_length)
open ConvexUnfolding.SectionC.SourcePlacement (centerY rootY literalSourceY)
open ConvexUnfolding.SectionC.SourceRounding (floorSqrt)
open ConvexUnfolding.SectionC.SourceHeightCompiler (factor)
open ConvexUnfolding.SectionC.SourceReferenceGradients (referenceGradients firstGradient tailGradients)
open ConvexUnfolding.SectionI.Reg3.HM

theorem lr_getD {ws : List Word} {ns : List Nat} (h : ListRel (fun w n => value w=n) ws ns) :
    ∀j, value (ws.getD j [])=ns.getD j 0 := by
  induction h with
  | nil => intro j; simp [value]
  | cons hab _ ih =>
    intro j
    cases j with
    | zero => simpa using hab
    | succ j => simpa using ih j

theorem map_range_congr {β : Type} (n : Nat) (F G : Nat → β) (h : ∀j, j<n → F j=G j) :
    (List.range n).map F=(List.range n).map G :=
  List.map_congr_left (fun j hj => h j (by simpa using hj))

theorem value_shiftF_append (u w : Word) :
    value (shiftW (fun _ => false) u++w)=2^u.length*value w := by
  rw [shiftW_spec,value_append]
  simp [List.map_const',value_zeros]

theorem two_pow_ne (n : Nat) : (2:Rat)^n≠0 := by
  have : ((2^n : Nat) : Rat)≠0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n))
  push_cast at this; exact this

theorem pos_of_ne {n : Nat} (h : n≠0) : 0<n := Nat.pos_of_ne_zero h

theorem HwB_num (b : Word) : mulP (differenceOf cK (fun b => lenW (secondWord b))) ZB b=
    productOf (differenceOf cK (fun b => lenW (secondWord b))) ZB b := rfl

theorem valid_NT (x : Word) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) : 0<(Interface.srcWeights x).length ∧ 0<Interface.srcT x := by
  have hc := BinarySource.compiled_contract x (BinarySource.compileSource src) (by simp [BinarySource.compile,hx])
  rw [Interface.srcWeights_of_parse hx,Interface.srcT_of_parse hx]
  exact ⟨by omega,hc.2.2.2.2.1⟩

theorem LU_length (x : Word) (H : Nat) : (LU (pairWords x (List.replicate H true))).length=
    SectionB.FiniteSchedule.compressionBits H := by
  simp only [LU,catF_spec,blockOf_spec,secondWord_pair,constWord,List.length_append,List.length_replicate,
    flatten_replicate_length]
  simp only [SectionB.FiniteSchedule.compressionBits,SectionB.FiniteSchedule.rowGapExponent,
    SectionB.FiniteSchedule.reliefExponent]
  omega

theorem trim_length (w : Word) : (trim w).length=SectionB.FiniteSchedule.bitLength (value w) := by
  rw [canonical_length _ (trim_canonical w),trim_value]

/-- **The registered source samples represent `sourceHeights`.** -/
theorem samplesW_spec (H : Word → Nat) (x : Word) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ∃sws, samplesW (pairWords x (List.replicate (H x) true))=encodeList sws ∧
      ListRel SampleRep sws (SectionC.SourceConstructor.sourceHeights (Interface.srcT x)
        (SectionB.FiniteSchedule.compressionBits (H x)) (Interface.srcWeights x)
        (SectionC.SourceFinitePrecision.initialBits (Interface.srcT x) (Interface.srcWeights x).length
          (SectionB.FiniteSchedule.compressionBits (H x)))) := by
  -- notation
  generalize ha : pairWords x (List.replicate (H x) true)=a
  generalize hws : Interface.srcWeights x=ws
  generalize hT : Interface.srcT x=T
  generalize hL : SectionB.FiniteSchedule.compressionBits (H x)=L
  obtain ⟨hN0,hT0⟩ := valid_NT x src hx
  rw [hws] at hN0; rw [hT] at hT0
  generalize hN : ws.length=N at hN0
  generalize hb : SectionC.SourceFinitePrecision.initialBits T N L=bits
  generalize hK : Kc N T L=K
  -- basic facts
  have exA : xA a=x := by rw [← ha]; simp [xA]
  obtain ⟨wws,ew,rw⟩ := weightsW_spec x src hx
  rw [hws] at rw
  have hwl : wws.length=N := by rw [← hN]; exact ListRel.length_eq rw
  have ewsL : wsL a=encodeList wws := by simp only [wsL,exA,ew]
  have eT : value (TwA a)=T := by simp only [TwA,exA]; rw [← hT]; exact targetW_spec x src hx
  have enU : nU a=List.replicate N true := by
    simp only [nU,ewsL,catMapW_spec,flatMap_const,hwl]
  have eN : value (NwA a)=N := by simp [NwA,enU,lenW_value]
  have eL : (LU a).length=L := by rw [← ha,LU_length,hL]
  have ebits : (bitsU a).length=bits := by
    simp only [bitsU,catF_spec,constWord,blockOf_spec,List.length_append,List.length_replicate,
      flatten_replicate_length,trimU,trim_length,eT,eN,eL]
    rw [← hb]; simp only [SectionC.SourceFinitePrecision.initialBits]; omega
  have eK : value (KwA a)=K := by
    simp only [KwA,mulP_value,cst_value,pow2P_value,eT,eL,eN]
    rw [← hK]; simp only [Kc]; simp only [Nat.mul_assoc]
  have ej : jList a=encodeList ((List.range N).map (fun j => List.replicate j true)) := by
    simp only [jList,idxListOf_eq,enU,List.length_replicate]
  have hNK : N≤K := by rw [← hK]; exact N_le_K N T L hT0
  have hj : ∀j, j<N → (Kc N T L : Rat)-(j:Rat)≠0 := fun j hj' => K_sub_ne N T L j hT0 hj'
  have hKq : ((K : Nat) : Rat)=(Kc N T L : Rat) := by rw [hK]
  -- stage T
  have etL : tList a=encodeList ((List.range N).map (fun j =>
      tElem (pairWords (pairWords (KwA a) (wsL a)) (List.replicate j true)))) := by
    simp only [tList,ej,mapWith_idx]
  have etv : ((List.range N).map (fun j => tElem (pairWords (pairWords (KwA a) (wsL a))
      (List.replicate j true)))).map value=tvalsAt K 0 ws := by
    rw [List.map_map,← hN,← tvalsAt_range K ws 0]
    apply map_range_congr
    intro j _
    simp only [Function.comp,tElem,mulP_value,differenceOf_spec,subtract_value,firstWord_pair,
      secondWord_pair,lenW_value,List.length_replicate,eK,ewsL,nthWord_spec,lr_getD rw,Nat.zero_add]
  have eS : ∀j, value (sumW (dropWord (pairWords (tList a) (List.replicate j true))))=Sfrom K j (ws.drop j) := by
    intro j
    rw [etL,dropWord_spec,sumW_value,List.length_replicate,List.map_drop,etv,tvalsAt_drop,tvalsAt_sum,
      Nat.zero_add]
  -- stage A, element j
  have eA : ∀j, j<N → Represents (YwB (pairWords (ctxA a) (List.replicate j true))) (literalSourceY N T L j) ∧
      value (RwB (pairWords (ctxA a) (List.replicate j true)))*1=
        value (RwB (pairWords (ctxA a) (List.replicate j true))) ∧
      rhoAt N T L bits ws j=(value (RwB (pairWords (ctxA a) (List.replicate j true))) : Rat)/(2:Rat)^bits := by
    intro j hjN
    generalize hbw : pairWords (ctxA a) (List.replicate j true)=b
    have ekB : value (kB b)=K := by rw [← hbw]; simp [kB,ctxA,eK]
    have etB : value (tB b)=T := by rw [← hbw]; simp [tB,ctxA,eT]
    have ebB : (bitsB b).length=bits := by rw [← hbw]; simp [bitsB,ctxA,ebits]
    have ejB : jB b=List.replicate j true := by rw [← hbw]; simp [jB]
    have ekmj : value (kmj b)=K-j := by
      simp only [kmj,differenceOf_spec,subtract_value,ekB,lenW_value,ejB,List.length_replicate]
    have hKpos : 0<K := by omega
    -- Y
    have rY : Represents (YwB b) (literalSourceY N T L j) := by
      apply encW_represents
      · simp only [mulP_value,cst_value,ekB,cDn]; exact Nat.mul_pos (by decide) hKpos
      · simp only [mulP_value,cst_value,ekmj,ekB]
        rw [Y_eq N T L j (by omega) hT0,centerY_eq,← hKq]
        push_cast
        rw [natCast_sub' K j (by omega)]
        have h1 : ((K:Nat):Rat)≠0 := by exact_mod_cast (show K≠0 by omega)
        simp only [cNn,cDn]
        push_cast
        grind
    -- previous Y
    have rP : Represents (pYwB b) (prevY N T L j) := by
      simp only [pYwB,condWord_spec,nonemptyWord_spec,ejB]
      cases j with
      | zero => simpa [constWord,prevY] using ratWord_represents rootY
      | succ j' =>
        simp only [List.replicate_succ,ne_eq,reduceCtorEq,not_false_eq_true,decide_true,List.headD_cons,
          ite_true,prevY]
        apply encW_represents
        · simp only [mulP_value,cst_value,ekB,cDn]; exact Nat.mul_pos (by decide) hKpos
        · simp only [mulP_value,addP_value,cst_value,ekmj,ekB]
          rw [Y_eq N T L j' (by omega) hT0,centerY_eq,← hKq]
          rw [show K-(j'+1)+1=K-j' by omega]
          push_cast
          rw [natCast_sub' K j' (by omega)]
          have h1 : ((K:Nat):Rat)≠0 := by exact_mod_cast (show K≠0 by omega)
          simp only [cNn,cDn]
          push_cast
          grind
    -- wanted
    have rW : Represents (wantB b) (wantedAt N T L j (ws.drop j)) := by
      apply encW_represents
      · simp only [mulP_value,cst_value,etB,ekmj]
        have h6 := Nat.two_pow_pos 600
        generalize 2^600=p6 at h6 ⊢
        exact Nat.mul_pos h6 (Nat.mul_pos hT0 (by omega))
      · have etl : tlB b=tList a := by rw [← hbw]; simp [tlB,ctxA]
        have eSw : value (SwB b)=Sfrom K j (ws.drop j) := by
          simp only [SwB,etl,ejB]; exact eS j
        simp only [mulP_value,cst_value,etB,ekmj,eSw,wantedAt,SectionC.SourcePlacementInputs.nu]
        have h1 : ((K:Rat))-(j:Rat)≠0 := by have := hj j hjN; rwa [← hKq] at this
        have h2 : (T:Rat)≠0 := by exact_mod_cast (show T≠0 by omega)
        have hc : (((2^600*(T*(K-j)) : Nat)) : Rat)=(2:Rat)^600*((T:Rat)*((K:Rat)-(j:Rat))) := by
          simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
          rw [natCast_sub' K j (by omega)]
        have h3 : ((2:Rat)^600)≠0 := two_pow_ne 600
        rw [hc,hKq]
        rw [hKq] at h1
        generalize (2:Rat)^600=P6 at h3 ⊢
        grind
    have rQ : Represents (qB b) (factor (prevY N T L j) (literalSourceY N T L j)*wantedAt N T L j (ws.drop j)) :=
      qmul_represents (factorW_represents _ _ b _ _ rP rY) rW
    have eR : value (RwB b)=Nat.sqrt (value (numQ b)*2^(2*bits)/value (denQ b)) := by
      simp only [RwB,isqrtW_value,divP_value,catF_spec,zeros2,value_shiftF_append,List.length_append,ebB]
      rw [show bits+bits=2*bits by omega,Nat.mul_comm]
    refine ⟨rY,Nat.mul_one _,?_⟩
    simp only [rhoAt]
    rw [floorSqrt_word rQ bits,eR]
    rfl
  -- stage A list
  have elA : listA a=encodeList ((List.range N).map (fun j => elemA (pairWords (ctxA a) (List.replicate j true)))) := by
    simp only [listA,ej,mapWith_idx]
  -- stage B
  generalize hPn : prodL ((List.range N).map (fun j => K-j))=Pn
  have ePw : value (PwA a)=Pn := by
    have e1 : (List.range N).map (value∘fun j => fElem (pairWords (KwA a) (List.replicate j true)))=
        (List.range N).map (fun j => K-j) := by
      apply map_range_congr
      intro j _
      simp only [Function.comp,fElem,differenceOf_spec,subtract_value,firstWord_pair,secondWord_pair,
        lenW_value,List.length_replicate,eK]
    simp only [PwA,ej,mapWith_idx,prodW_value,List.map_map]
    rw [e1,hPn]
  have hdiv : ∀j, j<N → (K-j)∣Pn := fun j hjN => by
    rw [← hPn]; exact dvd_prodL _ _ (List.mem_map.mpr ⟨j,by simpa using hjN,rfl⟩)
  have hPpos : 0<Pn := by
    rw [← hPn]; apply prodL_pos; intro t ht
    obtain ⟨j,hjm,rfl⟩ := List.mem_map.mp ht
    simp at hjm; omega
  generalize hRn : (fun j => value (RwB (pairWords (ctxA a) (List.replicate j true))))=Rn
  have ecl : cList a=encodeList ((List.range N).map (fun j =>
      cElem (pairWords (pairWords (pairWords (PwA a) (KwA a)) (listA a)) (List.replicate j true)))) := by
    simp only [cList,ej,mapWith_idx]
  have ecv : ((List.range N).map (fun j => cElem (pairWords (pairWords (pairWords (PwA a) (KwA a)) (listA a))
      (List.replicate j true)))).map value=(List.range N).map (fun j => Rn j*(Pn/(K-j))) := by
    rw [List.map_map]
    apply map_range_congr
    intro j hjN
    simp only [Function.comp,cElem,mulP_value,divP_value,differenceOf_spec,subtract_value,firstWord_pair,
      secondWord_pair,lenW_value,List.length_replicate,eK,ePw,elA,nthWord_spec,
      getD_range_map _ _ _ hjN,elemA,pairWith,← hRn]
  -- stage C, element j
  have eC : ∀j, j<N → SampleRep (elemC (pairWords (ctxC a) (List.replicate j true)))
      (literalSourceY N T L j,hval N T L bits ws j) := by
    intro j hjN
    obtain ⟨rY,_,rRho⟩ := eA j hjN
    refine ⟨_,_,rfl,?_,?_⟩
    · simp only [ctxC,cA,firstWord_pair,secondWord_pair,elA,nthWord_spec,List.length_replicate,
        getD_range_map _ _ _ hjN,elemA,pairWith]
      exact rY
    · apply encW_represents
      · simp only [mulP_value,pow2P_value,cP,cBits,ctxC,firstWord_pair,secondWord_pair,ebits,ePw]
        exact Nat.mul_pos (Nat.two_pow_pos _) hPpos
      · have eZ : value (ZB (pairWords (ctxC a) (List.replicate j true)))=
            ((List.range (j+1)).map (fun t => Rn t*(Pn/(K-t)))).sum := by
          simp only [ZB,differenceOf_spec,subtract_value,cS,cC,ctxC,firstWord_pair,secondWord_pair,sumW_value,
            ecl,dropWord_spec,List.length_append,List.length_replicate,List.length_singleton]
          rw [List.map_drop,ecv]
          have hs := sum_take_drop ((List.range N).map (fun t => Rn t*(Pn/(K-t)))) (j+1)
          rw [← List.map_take,List.take_range,Nat.min_eq_left (by omega)] at hs
          omega
        rw [HwB_num,productOf_spec,ConvexUnfolding.SectionF.SignedRationalField.product_value,eZ]
        simp only [mulP_value,pow2P_value,cK,cP,cBits,ctxC,firstWord_pair,secondWord_pair,ebits,ePw,
          differenceOf_spec,subtract_value,lenW_value,List.length_replicate,eK]
        simp only [hval,Gs]
        rw [← hKq]
        push_cast
        rw [natCast_sub' K j (by omega),cast_sum,List.map_map]
        have h2 : ((2:Rat)^bits)≠0 := two_pow_ne bits
        have hP : (Pn:Rat)≠0 := by exact_mod_cast (show Pn≠0 by omega)
        rw [show ((K:Rat)-(j:Rat))*((List.range (j+1)).map (Nat.cast∘fun t => Rn t*(Pn/(K-t)))).sum/
            ((2:Rat)^bits*(Pn:Rat))=((K:Rat)-(j:Rat))*(((List.range (j+1)).map
              (Nat.cast∘fun t => Rn t*(Pn/(K-t)))).sum/((2:Rat)^bits*(Pn:Rat))) by grind,
          sum_div,List.map_map]
        refine congrArg (fun s => ((K:Rat)-(j:Rat))*s) (congrArg List.sum (map_range_congr (j+1) _ _ (fun t ht => ?_)))
        have htN : t<N := by omega
        obtain ⟨m,hm⟩ := hdiv t htN
        have hKt : 0<K-t := by omega
        have hmq : Pn/(K-t)=m := by rw [hm]; exact Nat.mul_div_cancel_left m hKt
        simp only [Function.comp,hmq]
        rw [(eA t htN).2.2,show value (RwB (pairWords (ctxA a) (List.replicate t true)))=Rn t from congrFun hRn t]
        have hm0 : (m:Rat)≠0 := by
          have : m≠0 := by intro h0; rw [h0] at hm; omega
          exact_mod_cast this
        have hKt' : ((K:Rat))-(t:Rat)≠0 := by have := hj t htN; rwa [← hKq] at this
        have hPm : (Pn:Rat)=((K:Rat)-(t:Rat))*(m:Rat) := by
          rw [hm]; push_cast; rw [natCast_sub' K t (by omega)]
        rw [hPm]
        push_cast
        grind
  -- assemble
  refine ⟨(List.range N).map (fun j => elemC (pairWords (ctxC a) (List.replicate j true))),?_,?_⟩
  · simp only [samplesW,ej,mapWith_idx]
  · rw [← hN] at eC ⊢
    rw [sourceHeights_closed T L bits ws (by omega) hT0]
    rw [hN] at eC ⊢
    exact lr_range _ _ N eC

/-- **The registered source gradients.** -/
theorem sourceGradW_spec (H : Word → Nat) (x : Word) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ∃gws, sourceGradW (pairWords x (List.replicate (H x) true))=encodeList gws ∧
      ListRel GradRep gws (referenceGradients (rootY,0) (SectionC.SourceConstructor.sourceHeights (Interface.srcT x)
        (SectionB.FiniteSchedule.compressionBits (H x)) (Interface.srcWeights x)
        (SectionC.SourceFinitePrecision.initialBits (Interface.srcT x) (Interface.srcWeights x).length
          (SectionB.FiniteSchedule.compressionBits (H x))))) := by
  obtain ⟨sws,e,r⟩ := samplesW_spec H x src hx
  have hp : SampleRep (pairWords (ratWord rootY) (ratWord 0)) (rootY,0) :=
    ⟨_,_,rfl,ratWord_represents _,ratWord_represents _⟩
  obtain ⟨gws,e2,r2⟩ := gradW_spec _ _ hp sws _ r
  exact ⟨gws,by simp only [sourceGradW,e]; exact e2,r2⟩

/-- **Head and tail**: `firstGradient` and `tailGradients` of the source fan. -/
theorem sourceGradW_first_tail (H : Word → Nat) (x : Word) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    ∃g gws, sourceGradW (pairWords x (List.replicate (H x) true))=pairWords g (encodeList gws) ∧
      GradRep g (firstGradient (rootY,0) (SectionC.SourceConstructor.sourceHeights (Interface.srcT x)
        (SectionB.FiniteSchedule.compressionBits (H x)) (Interface.srcWeights x)
        (SectionC.SourceFinitePrecision.initialBits (Interface.srcT x) (Interface.srcWeights x).length
          (SectionB.FiniteSchedule.compressionBits (H x))))) ∧
      ListRel GradRep gws (tailGradients (rootY,0) (SectionC.SourceConstructor.sourceHeights (Interface.srcT x)
        (SectionB.FiniteSchedule.compressionBits (H x)) (Interface.srcWeights x)
        (SectionC.SourceFinitePrecision.initialBits (Interface.srcT x) (Interface.srcWeights x).length
          (SectionB.FiniteSchedule.compressionBits (H x))))) := by
  obtain ⟨sws,e,r⟩ := samplesW_spec H x src hx
  have hp : SampleRep (pairWords (ratWord rootY) (ratWord 0)) (rootY,0) :=
    ⟨_,_,rfl,ratWord_represents _,ratWord_represents _⟩
  obtain ⟨g,gws,e2,r1,r2⟩ := gradW_first_tail _ _ hp sws _ r
  exact ⟨g,gws,by simp only [sourceGradW,e]; exact e2,r1,r2⟩

end ConvexUnfolding.SectionI.Reg3
