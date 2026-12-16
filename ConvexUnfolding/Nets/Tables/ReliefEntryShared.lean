module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryRowSpec
public import ConvexUnfolding.Nets.Tables.ReliefEntryEnum

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Contact checks with the winding generators named by their axis, point and sheets

`rowOK` checks the same integer separation certificates as `SpecTable.methodOK`, but it first
splits the row specification into its literal fields and runs the enumerations of
`ReliefEntryEnum`. The winding generators of a row depend only on the axis, the point and the
two sheets, so rows that share them are evaluated once per declaration by the kernel. A band
plan is checked as the distance plan it stands for. `keysOK` matches the contacts of a block to
its rows through `actualSpecF`, which reads the same tables as `actualSpec`.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryShared
open ConvexUnfolding.SectionK.WindingGap EntryTable RecordCache

/-- `force n f = f n`, but the kernel first reduces `n` to a numeral, so lookups at equal
positions become equal expressions and share their cached tree builds. -/
def force {α : Sort _} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem force_eq {α : Sort _} (n : Nat) (f : Nat → α) : force n f=f n := by
  cases n <;> rfl

/-- A packed two-level table lookup, as in `RecordCache.slotA`. -/
def pk2 (T : Array (Array (Array Nat))) (bits i : Nat) : Nat :=
  force (i/32768) fun c => force (i/1024%32) fun d =>
    packed ((FastTable.ag ((FastTable.ag T c).getD #[]) d).getD #[]) bits (i%1024)

theorem pk2_eq (T : Array (Array (Array Nat))) (bits i : Nat) :
    pk2 T bits i=packed (((FastTable.ag ((FastTable.ag T (i/32768)).getD #[]) (i/1024%32))).getD #[]) bits (i%1024) := by
  simp only [pk2,force_eq]

/-- A three-level table lookup, as in `RecordCache.angleX`. -/
def lk3 {α : Type} (T : Array (Array (Array α))) (z : α) (i : Nat) : α :=
  force (i/1024) fun c => force (i/32%32) fun d =>
    ((FastTable.ag ((FastTable.ag ((FastTable.ag T c).getD #[]) d).getD #[]) (i%32))).getD z

theorem lk3_eq {α : Type} (T : Array (Array (Array α))) (z : α) (i : Nat) :
    lk3 T z i=((FastTable.ag (((FastTable.ag ((FastTable.ag T (i/1024)).getD #[]) (i/32%32))).getD #[]) (i%32))).getD z := by
  simp only [lk3,force_eq]

/-- The contact entry word, as in `entry`. -/
def entryF (i : Nat) : Nat :=
  force (i/256) fun c => packed ((FastTable.ag caseEntries c).getD #[]) 50 (i%256)

/-- `actualSpec` through forced lookups. -/
def actualSpecF (i : Nat) : RowSpec :=
  let e := entryF i
  let sa := pk2 slotAT 13 i
  let sk := sheetPair (sheetOf (e%65536)) (sheetOf ((e>>>16)%65536))
  ⟨pk2 angleIdT 11 (pk2 slotET 12 i),pk2 faceVectorT 10 sa,pk2 faceVectorT 10 (pk2 slotBT 13 i),
    pk2 facePointT 9 sa,sk.1,sk.2⟩

theorem actualSpecF_eq (i : Nat) : actualSpecF i=actualSpec i := by
  simp only [actualSpecF,entryF,pk2_eq,force_eq]
  rfl

/-- `fastVelocityZ` through forced lookups. -/
def velocityF (i : Nat) : ZVelocity :=
  if i≤2380 then force (i/128) fun a => force (i/8%16) fun b =>
    ((FastTable.ag (((FastTable.ag ((FastTable.ag vHotBooks a).getD #[]) b)).getD #[]) (i%8))).getD default
  else velocityZ i

theorem velocityF_eq (i : Nat) : velocityF i=fastVelocityZ i := by
  simp only [velocityF,force_eq]
  rfl

/-- The projection axis of a row. -/
def axisK (axis : Nat) : Pair := (lk3 angleXT 0 axis,lk3 angleYT 0 axis)

/-- The winding generators of a row. -/
def gensK (axis point sa sb : Nat) : List Generator :=
  columnsZ (fastTerms sa sb)
    (fun n => projectZ (axisK axis) (velocityF (pk2 turnVectorT 12 (pk2 turnSlotT 11 (29*point+n)))))

/-- The projected offset of a row. -/
def pairK (axis va vb : Nat) : Pair :=
  projectZ (axisK axis) (minusZ (velocityF va) (velocityF vb))

/-- The integer error bound of a row. -/
def errK (axis : Nat) : Int := ((lk3 angleDenT 0 axis*G/2^900:Nat):Int)

/-- The plan of a row on its generators, offset and error bound. -/
def planOK (gs : List Generator) (p : Pair) (e : Int) : Method → Bool
  | .distance pv n => Modular.distancePass pv (n:Int) gs p e
  | .modular hs => Enum.quickF hs gs p e
  | .lattice axes order pv => Lattice.checkWith Enum.fastF (orderedAxes axes order) pv gs p e
  | .band _ => false

def rowOK : RowSpec → Method → Bool
  | ⟨a,va,vb,pt,sa,sb⟩,m => planOK (gensK a pt sa sb) (pairK a va vb) (errK a) m

def rowsOK (l : List (RowSpec × Method)) : Bool := l.all fun r => rowOK r.1 r.2

theorem rowsOK_append (a b : List (RowSpec × Method)) (ha : rowsOK a=true) (hb : rowsOK b=true) :
    rowsOK (a++b)=true := by
  simp only [rowsOK,List.all_append,Bool.and_eq_true] at *
  exact ⟨ha,hb⟩

theorem spec_row_split (s : RowSpec) :
    specRow s=(lk3 angleDenT 0 s.axis*G,pairK s.axis s.va s.vb,gensK s.axis s.point s.sheetA s.sheetB) := by
  simp only [specRow,pairK,gensK,axisK,velocityF_eq,lk3_eq,pk2_eq]
  rfl

theorem row_pays (i : Nat) (s : RowSpec) (eqv : actualSpec i=s) (m : Method) (pass : rowOK s m=true) :
    CachedGap i := by
  have row : specRow s=entryRow i := eqv ▸ spec_row i
  rw [spec_row_split] at row
  obtain ⟨a,va,vb,pt,sa,sb⟩ := s
  cases m with
  | distance p n =>
    apply cached_distance_gap i p n
    unfold cachedDistance
    rw [←row]
    exact pass
  | modular hs =>
    apply cached_quick_gap i hs
    unfold cachedQuickModular
    rw [←row]
    have h : Enum.quickF hs (gensK a pt sa sb) (pairK a va vb) (errK a)=true := pass
    rw [Enum.quickF_eq] at h
    exact h
  | lattice axes order pivot =>
    apply cached_pruned_gap i axes order pivot
    unfold cachedPrunedLattice
    rw [←row]
    have h : Lattice.checkWith Enum.fastF (orderedAxes axes order) pivot (gensK a pt sa sb) (pairK a va vb)
      (errK a)=true := pass
    rw [Enum.fastF_eq] at h
    exact h
  | band k => simp [rowOK,planOK] at pass

/-- Every contact of the block is matched to a checked row. -/
def keysOK (base width word : Nat) (rows : List (RowSpec × Method)) : Bool :=
  (List.range width).all fun j =>
    let k := primaryIndex word j
    decide (k<rows.length ∧ actualSpecF (base+j)=(rows.getD k default).1)

theorem block_sound (base width word : Nat) (rows : List (RowSpec × Method))
    (hk : keysOK base width word rows=true) (hp : rowsOK rows=true)
    (i : Nat) (lo : base≤i) (hi : i<base+width) : CachedGap i := by
  have hj : i-base<width := by omega
  have ck := List.all_eq_true.mp hk (i-base) (List.mem_range.mpr hj)
  have key : primaryIndex word (i-base)<rows.length ∧
      actualSpecF (base+(i-base))=(rows.getD (primaryIndex word (i-base)) default).1 := of_decide_eq_true ck
  rw [show base+(i-base)=i by omega,actualSpecF_eq] at key
  have mem : rows.getD (primaryIndex word (i-base)) default∈rows := by
    simp only [FastTable.getD_eq,List.getElem?_eq_getElem key.1,Option.getD_some]
    exact List.getElem_mem key.1
  exact row_pays i _ key.2 _ (List.all_eq_true.mp hp _ mem)

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryShared
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryShared.block_sound
