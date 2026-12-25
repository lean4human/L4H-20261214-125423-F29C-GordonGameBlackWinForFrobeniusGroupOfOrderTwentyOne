import Target

-- Terrace
namespace Gordon
def finalStatement : Prop :=
  ¬ gordonFirstWins f21Advance 0 ∧
    terracePlay f21Advance 0 f21Terrace ∧ f21Terrace.length = 20 ∧
    ∀ steps, terracePlay f21Advance 0 steps → steps.length ≤ 20

open Finset

theorem terrace : terracePlay f21Advance 0 f21Terrace := by
  unfold terracePlay terracePositions f21Terrace
  decide +kernel

theorem bound (l : List (Fin 21)) (h : terracePlay f21Advance 0 l) : l.length ≤ 20 := by
  have w : (0 : Fin 21) ∉ l.toFinset := by simpa using h.2.1
  have p := card_le_univ (insert (0:Fin 21) l.toFinset)
  rw [card_insert_of_notMem w,List.toFinset_card_of_nodup h.1,Fintype.card_fin] at p
  omega

theorem reduce : finalStatement ↔ ¬ gordonFirstWins f21Advance 0 :=
  ⟨fun h => h.1, fun h => ⟨h,terrace,rfl,bound⟩⟩
end Gordon

-- Symmetry
namespace Gordon
abbrev E := Fin 21
open Finset

theorem congruent (f : E ≃ E) (hf : ∀ i j, f (f21Advance i j) = f21Advance (f i) (f j))
    (n : ℕ) (x : E) (V U : Finset E) :
    gordonWins f21Advance n (f x) (V.map f.toEmbedding) (U.map f.toEmbedding) ↔
    gordonWins f21Advance n x V U := by
  induction n generalizing x V U with
  | zero => simp only [gordonWins]
  | succ n ih =>
    rw [gordonWins,gordonWins]
    have step (i : E) :
        gordonLegal f21Advance (f x) (V.map f.toEmbedding) (U.map f.toEmbedding) (f i) ∧
          ¬ gordonWins f21Advance n (f21Advance (f x) (f i))
            (insert (f21Advance (f x) (f i)) (V.map f.toEmbedding))
            (insert (f i) (U.map f.toEmbedding)) ↔
        gordonLegal f21Advance x V U i ∧ ¬ gordonWins f21Advance n (f21Advance x i)
          (insert (f21Advance x i) V) (insert i U) := by
      rw [← ih (f21Advance x i) (insert (f21Advance x i) V) (insert i U)]
      simp [gordonLegal,← hf]
    constructor
    · rintro ⟨y,a⟩
      obtain ⟨i,rfl⟩ := f.surjective y
      exact ⟨i,(step i).mp a⟩
    · rintro ⟨i,a⟩
      exact ⟨f i,(step i).mpr a⟩

def after (i : E) := gordonWins f21Advance 20 i {0,i} {i}

theorem moves (i : E) (f : E ≃ E) (z : f 0 = 0)
    (hf : ∀ i j, f (f21Advance i j) = f21Advance (f i) (f j)) :
    after (f i) ↔ after i := by
  simpa [after,z] using congruent f hf 20 i {0,i} {i}

theorem allReplies : (¬ gordonFirstWins f21Advance 0) ↔ ∀ i : E, i ≠ 0 → after i := by
  have idl (i : E) : f21Advance 0 i = i := by revert i; decide +kernel
  unfold gordonFirstWins
  rw [Fintype.card_fin,gordonWins]
  simp [gordonLegal,idl,after,Finset.pair_comm]
end Gordon

-- Orbits
namespace Gordon
def permute (a b : ℕ) (i : E) : E :=
  ⟨i.val / 7 * 7 + (a * (i.val % 7) + b * (2^(i.val/7) - 1)) % 7,by omega⟩

def scale : E ≃ E where
  toFun := permute 3 0
  invFun := permute 5 0
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem scale0 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 0 + i.val,by omega⟩
    scale (f21Advance z k) = f21Advance (scale z) (scale k) := by decide +kernel
theorem scale1 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 1 + i.val,by omega⟩
    scale (f21Advance z k) = f21Advance (scale z) (scale k) := by decide +kernel
theorem scale2 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 2 + i.val,by omega⟩
    scale (f21Advance z k) = f21Advance (scale z) (scale k) := by decide +kernel
theorem scaleMove (i : E) : after (scale i) ↔ after i := by
  apply moves _ _ (by rfl)
  intro j k
  fin_cases j
  · exact scale0 0 k
  · exact scale0 1 k
  · exact scale0 2 k
  · exact scale0 3 k
  · exact scale0 4 k
  · exact scale0 5 k
  · exact scale0 6 k
  · exact scale1 0 k
  · exact scale1 1 k
  · exact scale1 2 k
  · exact scale1 3 k
  · exact scale1 4 k
  · exact scale1 5 k
  · exact scale1 6 k
  · exact scale2 0 k
  · exact scale2 1 k
  · exact scale2 2 k
  · exact scale2 3 k
  · exact scale2 4 k
  · exact scale2 5 k
  · exact scale2 6 k
def shift : E ≃ E where
  toFun := permute 1 1
  invFun := permute 1 6
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel
theorem shift0 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 0 + i.val,by omega⟩
    shift (f21Advance z k) = f21Advance (shift z) (shift k) := by decide +kernel
theorem shift1 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 1 + i.val,by omega⟩
    shift (f21Advance z k) = f21Advance (shift z) (shift k) := by decide +kernel
theorem shift2 : ∀ i : Fin 7, ∀ k : E,
    let z : E := ⟨7 * 2 + i.val,by omega⟩
    shift (f21Advance z k) = f21Advance (shift z) (shift k) := by decide +kernel
theorem shiftMove (i : E) : after (shift i) ↔ after i := by
  apply moves _ _ (by rfl)
  intro j k
  fin_cases j
  · exact shift0 0 k
  · exact shift0 1 k
  · exact shift0 2 k
  · exact shift0 3 k
  · exact shift0 4 k
  · exact shift0 5 k
  · exact shift0 6 k
  · exact shift1 0 k
  · exact shift1 1 k
  · exact shift1 2 k
  · exact shift1 3 k
  · exact shift1 4 k
  · exact shift1 5 k
  · exact shift1 6 k
  · exact shift2 0 k
  · exact shift2 1 k
  · exact shift2 2 k
  · exact shift2 3 k
  · exact shift2 4 k
  · exact shift2 5 k
  · exact shift2 6 k

theorem three : finalStatement ↔ after 1 ∧ after 7 ∧ after 14 := by
  rw [reduce,allReplies]
  constructor
  · intro h
    exact ⟨h 1 (by decide),h 7 (by decide),h 14 (by decide)⟩
  rintro ⟨h1,h7,h14⟩ i hi
  have h3 : after 3 := (scaleMove 1).mpr h1
  have h2 : after 2 := (scaleMove 3).mpr h3
  have h6 : after 6 := (scaleMove 2).mpr h2
  have h4 : after 4 := (scaleMove 6).mpr h6
  have h5 : after 5 := (scaleMove 4).mpr h4
  have h8 : after 8 := (shiftMove 7).mpr h7
  have h9 : after 9 := (shiftMove 8).mpr h8
  have h10 : after 10 := (shiftMove 9).mpr h9
  have h11 : after 11 := (shiftMove 10).mpr h10
  have h12 : after 12 := (shiftMove 11).mpr h11
  have h13 : after 13 := (shiftMove 12).mpr h12
  have h17 : after 17 := (shiftMove 14).mpr h14
  have h20 : after 20 := (shiftMove 17).mpr h17
  have h16 : after 16 := (shiftMove 20).mpr h20
  have h19 : after 19 := (shiftMove 16).mpr h16
  have h15 : after 15 := (shiftMove 19).mpr h19
  have h18 : after 18 := (shiftMove 15).mpr h15
  fin_cases i
  · exact (hi rfl).elim
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
end Gordon

-- Lookup
namespace Gordon
open Finset
def rep (m : ℕ) (s : Finset E) := ∀ i : E, m.testBit i.val = true ↔ i ∈ s

theorem rep_insert {m : ℕ} {s : Finset E} (h : rep m s) (v : E) :
    rep (m ||| 2^v.val) (insert v s) := by
  intro i
  rw [Nat.testBit_or,Bool.or_eq_true,h,mem_insert]
  by_cases e : i = v
  · subst i; simp
  · simp [e,Nat.testBit_two_pow_of_ne (show v.val ≠ i.val by exact fun u => e (Fin.ext u.symm))]

def table : ℕ := 1731168573243069384787267430686477454286707162526476608762482197517725179811733705607106978423527431638180978836167076448367530197991659046032615010225144976370943796169549410610073554147396554893745996071638639092211038716534317093010661396143167595205200138702491502209501235235976963445604390628868579911936557784847671931200884169214053023352106568466344917398890283615898932852569415238581963345360555572953304084625646139657138711811283616148281446677204419629996348016108898954869444590245067457672549711158235527792684573019314392687432768611702404176316136693125343376639557838931718401310242952263977827303698603323471286501236242047634308338956879628320
def next (x i : ℕ) : ℕ := (table >>> ((21*x+i)*5)) % 32

theorem next_eq (x i : E) : next x i = (f21Advance x i).val := by
  revert x i
  decide +kernel

def slice (v k : ℕ) := (v >>> (7*k)) % 128

theorem slice_test (v k : ℕ) (i : Fin 7) :
    (slice v k).testBit i.val = v.testBit (7*k+i.val) := by
  unfold slice
  rw [show (128:ℕ) = 2^7 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [i.isLt,Nat.add_comm]

def occupied (v u x s : ℕ) := u.testBit s || v.testBit (next x s)

theorem occ_spec {v u : ℕ} {V U : Finset E} (hv : rep v V) (hu : rep u U) (x s : E) :
    occupied v u x s = false ↔ gordonLegal f21Advance x V U s := by
  simp only [occupied,next_eq,Bool.or_eq_false_iff,gordonLegal,← hv (f21Advance x s),← hu s]
  simp
end Gordon

-- Scanner
namespace Gordon

def shut (v u x : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => occupied v u x k && shut v u x k

theorem shut_spec (v u x n : ℕ) (h : shut v u x n = true) (i : ℕ) (a : i < n) :
    occupied v u x i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [shut,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|e
    · exact e.symm ▸ h.1
    exact ih h.2 e

def addBit (m s : ℕ) := m ||| 2^s

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool

def reply (child : Test) (x v u i j d : ℕ) : Bool :=
  let y := next x i
  let v' := addBit v y
  let u' := addBit u i
  let z := next y j
  decide (j < 21) && !occupied v' u' y j &&
    child z (addBit v' z) (addBit u' j) d

-- A node is a sequence of records. Each record contains a possible
-- White move, a legal Black reply and the size of the child in bits.
def scan (child : Test) (x v u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,seen,_ => shut v seen x 21
  | n+1,seen,d =>
    if d = 0 then shut v seen x 21 else
    let i := d % 32
    let j := (d >>> 5) % 32
    let sz := (d >>> 10) % 2097152
    let rest := d >>> 31
    decide (i < 21) && reply child x v u i j (rest % (2^sz)) &&
      scan child x v u n (addBit seen i) (rest >>> sz)

def run : ℕ → Test
  | 0 => fun x v u _ => shut v u x 21
  | k+1 => fun x v u d => scan (run k) x v u 21 u d

def Sound (child : Test) (fuel : ℕ) := ∀ (x : E) (v u d : ℕ) (V U : Finset E),
  rep v V → rep u U → child x v u d = true → ¬gordonWins f21Advance fuel x V U

theorem reply_spec {child : Test} {n : ℕ} (h : Sound child n)
    (x i : E) (v u j d : ℕ) (V U : Finset E) (hv : rep v V) (hu : rep u U)
    (a : reply child x v u i j d = true) :
    gordonWins f21Advance (n+1) (f21Advance x i)
      (insert (f21Advance x i) V) (insert i U) := by
  unfold reply at a
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, next_eq] at a
  let s : E := ⟨j,a.1.1⟩
  let y := f21Advance x i
  have yv := rep_insert hv y
  have iu := rep_insert hu i
  rw [gordonWins]
  refine ⟨s,(occ_spec yv iu y s).mp a.1.2,?_⟩
  apply h _ _ _ d _ _ (rep_insert yv (f21Advance y s)) (rep_insert iu s)
  rw [← next_eq]
  exact a.2
end Gordon

-- Sound
namespace Gordon

theorem scan_spec {child : Test} {fuel : ℕ} (h : Sound child fuel)
    (x i : E) (v u : ℕ) (V U : Finset E) (hv : rep v V) (hu : rep u U)
    (k seen d : ℕ) (e : occupied v seen x i = false)
    (a : scan child x v u k seen d = true) :
    gordonWins f21Advance (fuel+1) (f21Advance x i)
      (insert (f21Advance x i) V) (insert i U) := by
  induction k generalizing seen d with
  | zero =>
    exact (Bool.false_ne_true (e.symm.trans (shut_spec v seen x 21 a i i.isLt))).elim
  | succ k ih =>
    rw [scan] at a
    split at a
    · exact (Bool.false_ne_true (e.symm.trans (shut_spec v seen x 21 a i i.isLt))).elim
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    by_cases q : d % 32 = i.val
    · rw [q] at a
      exact reply_spec h x i _ _ _ _ _ _ hv hu a.1.2
    apply ih _ _ _ a.2
    unfold addBit occupied
    rw [Nat.testBit_or,Nat.testBit_two_pow_of_ne q,Bool.or_false]
    exact e

theorem run_sound (k : ℕ) : Sound (run k) (2*k+1) := by
  induction k with
  | zero =>
    intro x v u d V U hv hu a
    rw [gordonWins]
    rintro ⟨i,l,_⟩
    exact Bool.false_ne_true (((occ_spec hv hu x i).mpr l).symm.trans
      (shut_spec v u x 21 a i i.isLt))
  | succ k ih =>
    intro x v u d V U hv hu a
    rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega,gordonWins]
    rintro ⟨i,l,w⟩
    exact w (scan_spec ih x i v u V U hv hu 21 u d ((occ_spec hv hu x i).mpr l) a)
end Gordon

-- Glue
namespace Gordon

def Lose (n x v u : ℕ) := ∀ (p : E) (V U : Finset E),
    x = p.val → rep v V → rep u U → ¬ gordonWins f21Advance (2*n+1) p V U

theorem leaf {k x v u : ℕ} (d : ℕ) (a : run k x v u d = true) : Lose k x v u := by
  intro p V U e hv hu
  subst x
  exact run_sound k _ _ _ _ _ _ hv hu a

def Cover (k x v u seen : ℕ) := ∀ (p i : E) (V U : Finset E),
    x = p.val → rep v V → rep u U → occupied v seen x i = false →
    gordonWins f21Advance (2*k+1+1) (f21Advance p i) (insert (f21Advance p i) V) (insert i U)

theorem done {k x v u seen : ℕ} (a : shut v seen x 21 = true) : Cover k x v u seen := by
  intro p i V U _ _ _ e
  exact (Bool.false_ne_true (e.symm.trans (shut_spec v seen x 21 a i i.isLt))).elim

theorem more {k x v u seen : ℕ} (i j : ℕ)
    (a : reply (fun _ _ _ _ => true) x v u i j 0 = true)
    (c : Lose k (next (next x i) j) (addBit (addBit v (next x i)) (next (next x i) j))
      (addBit (addBit u i) j))
    (b : Cover k x v u (addBit seen i)) : Cover k x v u seen := by
  intro p t V U e hv hu r
  by_cases y : i = t.val
  · subst i x
    unfold reply at a
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,next_eq] at a
    let s : E := ⟨j,a.1.1⟩
    let z := f21Advance p t
    have yv := rep_insert hv z
    have tu := rep_insert hu t
    rw [gordonWins]
    refine ⟨s,(occ_spec yv tu z s).mp a.1.2,?_⟩
    rw [next_eq] at c
    change Lose k (next z s) (addBit (addBit v z) (next z s)) (addBit (addBit u t) s) at c
    rw [next_eq] at c
    exact c _ _ _ rfl (rep_insert yv _) (rep_insert tu _)
  apply b p t V U e hv hu
  unfold occupied addBit
  rw [Nat.testBit_or,Nat.testBit_two_pow_of_ne y,Bool.or_false]
  exact r

theorem branch {k x v u : ℕ} (a : Cover k x v u u) : Lose (k+1) x v u := by
  intro p V U e hv hu
  subst x
  rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega,gordonWins]
  rintro ⟨i,l,w⟩
  exact w (a p i V U rfl hv hu ((occ_spec hv hu p i).mpr l))

theorem opening (i j : E) (h : gordonLegal f21Advance i {0,i} {i} j)
    (a : Lose 9 (f21Advance i j) (1 ||| 2^i.val ||| 2^(f21Advance i j).val)
      (2^i.val ||| 2^j.val)) : after i := by
  have zero : rep 0 ∅ := by intro t; simp
  have one : rep 1 {0} := by simpa using rep_insert zero 0
  have u : rep (2^i.val) {i} := by simpa using rep_insert zero i
  have v : rep (1 ||| 2^i.val) {0,i} := by
    simpa only [Finset.pair_comm] using rep_insert one i
  unfold after
  rw [gordonWins]
  exact ⟨j,h,a _ _ _ rfl (rep_insert v _) (rep_insert u _)⟩
end Gordon
