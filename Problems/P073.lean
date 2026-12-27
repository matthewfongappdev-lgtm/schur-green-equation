import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Basic

namespace P073

inductive Colour where
  | red | blue | green
  deriving DecidableEq

abbrev Point (n : ℕ) := Set.Icc 1 n
abbrev Colouring (n : ℕ) := Point n → Colour

def sumFree {n : ℕ} (c : Colouring n) (a : Colour) : Prop :=
  ∀ x y t : Point n, c x = a → c y = a → c t = a →
    x.val + y.val ≠ t.val

def full (k n : ℕ) (c : Colouring n) : Prop :=
  sumFree c .red ∧ sumFree c .blue ∧
  ∀ (x : Fin k → Point n) (t : Point n), (∀ i, c (x i) = .green) →
    c t = .green → (∑ i, (x i).val) ≠ t.val

def restricted (k n : ℕ) (c : Colouring n) : Prop :=
  sumFree c .red ∧ sumFree c .blue ∧
  ∀ x y z t : Point n, c x = .green → c y = .green → c z = .green →
    c t = .green → x.val + y.val + (k - 2) * z.val ≠ t.val

def threshold (valid : (n : ℕ) → Colouring n → Prop) (s : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ¬ ∃ c, valid n c} s

def agree (k s : ℕ) : Prop :=
  {c | full k (s - 1) c} = {c | restricted k (s - 1) c}

def eligible (k : ℕ) : Prop :=
  6 ≤ k ∧ k % 11 ∉ ({6, 7, 8, 9} : Set ℕ)

def S (k : ℕ) : ℕ := if k % 5 = 1 then 9 * k - 5 else 9 * k - 4

lemma weaken {k n : ℕ} (hk : 2 ≤ k) {c : Colouring n} (hc : full k n c) :
    restricted k n c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m] at hc ⊢
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro x y z t hx hy hz ht he
  apply hc.2.2 (Fin.cons x (Fin.cons y (fun _ : Fin m => z))) t _ ht
  · simp [Fin.sum_univ_succ]
    simp at he
    omega
  · intro i
    refine Fin.cases (by simpa using hx) (fun j => ?_) i
    refine Fin.cases (by simpa using hy) (fun l => ?_) j
    simpa using hz

lemma transfer {k s : ℕ} (hk : 2 ≤ k) (hf : threshold (full k) s)
    (hu : ¬ ∃ c, restricted k s c) : threshold (restricted k) s := by
  refine ⟨⟨hf.1.1, hu⟩, ?_⟩
  intro n hn
  exact hf.2 (show 0 < n ∧ ¬ ∃ c, full k n c from
    ⟨hn.1, fun ⟨c, hc⟩ => hn.2 ⟨c, weaken hk hc⟩⟩)

def paint (n r b : ℕ) : Colouring n := fun i =>
  if r.testBit i.val then .red else if b.testBit i.val then .blue else .green

def check (k n r b g p : ℕ) : Bool :=
  (List.range n).all fun j =>
    let i := j+1
    (!r.testBit i || ((r <<< i) &&& r) == 0) &&
    (!b.testBit i || ((b <<< i) &&& b) == 0) &&
    (r.testBit i || b.testBit i || g.testBit i) &&
    (!g.testBit i || ((g <<< i) ||| p) == p) &&
    (!g.testBit i || ((p <<< ((k-2)*i)) &&& g) == 0)

lemma apart {a b i j t : ℕ} (h : (a <<< i) &&& b = 0)
    (ha : a.testBit j) (hb : b.testBit t) : j+i ≠ t := by
  rintro rfl
  have := congrArg (fun m : ℕ => m.testBit (j+i)) h
  simp [Nat.testBit_shiftLeft, ha, hb] at this

lemma checked {k n r b g p : ℕ} (h : check k n r b g p) :
    restricted k n (paint n r b) := by
  unfold check at h
  have rule (x : Point n) := List.all_eq_true.mp h
    (x.val-1) (List.mem_range.mpr (by have := x.property.1; have := x.property.2; omega))
  have pred (x : Point n) : x.val - 1 + 1 = x.val := Nat.sub_add_cancel x.property.1
  simp only [pred,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at rule
  have green (x : Point n) (hx : paint n r b x = .green) : g.testBit x.val := by
    unfold paint at hx
    split at hx <;> try contradiction
    split at hx <;> try contradiction
    rcases (rule x).1.1.2 with (hr|hb)|hg
    · contradiction
    · contradiction
    · exact hg
  refine ⟨?_, ?_, ?_⟩
  · intro x y t hx hy ht
    have red (i : Point n) (hi : paint n r b i = .red) : r.testBit i.val := by
      unfold paint at hi
      split at hi
      · assumption
      · split at hi <;> contradiction
    exact apart ((rule y).1.1.1.1.resolve_left (by simp [red y hy])) (red x hx) (red t ht)
  · intro x y t hx hy ht
    have blue (i : Point n) (hi : paint n r b i = .blue) : b.testBit i.val := by
      unfold paint at hi
      split at hi
      · contradiction
      · split at hi <;> first | assumption | contradiction
    exact apart ((rule y).1.1.1.2.resolve_left (by simp [blue y hy])) (blue x hx) (blue t ht)
  · intro x y z t hx hy hz ht
    have gx := green x hx
    have gy := green y hy
    have gz := green z hz
    have hp := (rule y).1.2.resolve_left (by simp [gy])
    have bit := congrArg (fun m : ℕ => m.testBit (x.val+y.val)) hp
    simp [Nat.testBit_shiftLeft, gx] at bit
    exact apart ((rule z).2.resolve_left (by simp [gz])) bit (green t ht)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

lemma word10 : restricted 10 85 (paint 85 44920368660241202571971154 29950152710286862000206220) :=
  checked (g := 2500731084808202609017888) (p := 6046396774453338260744985902985077769287478313984) (by decide +kernel)

lemma word11 : restricted 11 93 (paint 93 11500550319599894565573118546 7667236658863216712541942156) :=
  checked (g := 639253650102973120270926880) (p := 395678845810450239869361280016157006884506785811563520) (by decide +kernel)

lemma word12 : restricted 12 103 (paint 103 2942942718119058033840502231570 15377930614529055342839984824716) :=
  checked (g := 1961536271003557047266764229728) (p := 2902805397840521184794398205351355596141104042998308694891520) (by decide +kernel)

lemma bad12 : ∃ c, restricted 12 103 c ∧ ¬ full 12 103 c := by
  refine ⟨_, word12, fun hf => ?_⟩
  let f : Fin 12 → Point 103 := fun i =>
    if i.val < 9 then ⟨5, by decide⟩ else ⟨6, by decide⟩
  apply hf.2.2 f ⟨63, by decide⟩ _ (by decide)
  · simp [Fin.sum_univ_succ, f]
  · intro i
    unfold f
    split <;> decide

lemma word13 : restricted 13 113 (paint 113 3266285784699870321204046967670866 15828007991032056278639638382928652) :=
  checked (g := 1674893658407383914278299966280864) (p := 2282898683800053122062388294438051704498038551092774360664290022400) (by decide +kernel)

lemma bad13 : ∃ c, restricted 13 113 c ∧ ¬ full 13 113 c := by
  refine ⟨_, word13, fun hf => ?_⟩
  let f : Fin 13 → Point 113 := fun i =>
    if i.val < 4 then ⟨5, by decide⟩ else ⟨7, by decide⟩
  apply hf.2.2 f ⟨83, by decide⟩ _ (by decide)
  · simp [Fin.sum_univ_succ, f]
  · intro i
    unfold f
    split <;> decide

lemma word14 : restricted 14 122 (paint 122 6088338943878732726875603625604359314 514284642169499183768754013709845260) :=
  checked (g := 4031200380231095072586098842928552032) (p := 12539707963156105138872172714232109349212929911866276354242632093413088256) (by decide +kernel)

lemma word15 : restricted 15 131 (paint 131 3510018847215851766666149142721814931538 526717982883854059683435304250557731212) :=
  checked (g := 1407781040635309589064409271935918720544) (p := 1916179610811814070626877584145995236979466261897890859247119276047425678918656) (by decide +kernel)

lemma word16 : restricted 16 139 (paint 139 539533825721967587785533352197622598087052 152595519442536188120160254848252090892400) :=
  checked (g := 701667229743660170440288784994647905144322) (p := 489001817904181179570683142864727705185722791648592272725366253638682024032805329924) (by decide +kernel)

lemma word21 : restricted 21 184 (paint 184 9486877157741216742218338739501913993830289803993727756 36869709569256989090467484521330515450578309723450179824) :=
  checked (g := 2683270580710237634781281607977464431391052382431362050) (p := 4552560028219121893298707835930318101439587025591998120135677526156658028884649062930317635945506001170495492) (by decide +kernel)

lemma word22 : restricted 22 194 (paint 194 26120842705295197171536826291650884710972479230577219816018 9518478107344396960388878194359722473105163456225913610636) :=
  checked (g := 14577493070453851978760610899650724144741200868909142676512) (p := 185570661320653564395091597943880421248887404250159806700885363344285570448212823279800157916632258808319325164962816) (by decide +kernel)

lemma word23 : restricted 23 203 (paint 203 4146126952158114763989427408060274053663162877667667872336466 19698760157745195828757813296560657382800051529482764311269516) :=
  checked (g := 1866121598240533815924152772837670203892033493374253181216032) (p := 3040390985489576074648645116423873645265033678879114401969913367360149168543112492654429719503420881253630550984304731136) (by decide +kernel)

lemma word24 : restricted 24 212 (paint 212 3818501057693400876668047583380559101794760071202856090781499986 6797658947481966578202124864797704064443225518690292740533793164) :=
  checked (g := 2547876453394280882369581012280540873623901335175490075473579040) (p := 4891302383791770664823185206738923269750090106391570009927944766573251281503131976998667630054943599625820383017263563573134336) (by decide +kernel)

lemma word25 : restricted 25 221 (paint 221 4348272339596961679685224225478388274158310434693054475244830542418 638774246564690659451388094330533484815489843634062823764022534540) :=
  checked (g := 1752940080626007609530141451945985909435485827308025821267049485344) (p := 2953877074775291341592777021119675401997476512800852389546547683530716735506147234717901887238988553564502810380703444154185701032960) (by decide +kernel)

lemma word26 : restricted 26 229 (paint 229 55767952535977240622556672908636530962055631359184707371973340172684 1619072614944643593835244788070029064918930167111278708766714636656752) :=
  checked (g := 50596019217020112400887504590590767231791444572133222651943079120386) (p := 1443719386412433801163419127241858862383267562009356850693015633777498641642809761092941154902550811790439090567208534471259982351047684) (by decide +kernel)

lemma word27 : restricted 27 239 (paint 239 925738051947666830235460613088833269342744472113002030223130645991141772 829019150217375671090668674061513955877352209591545315353415971065938032) :=
  checked (g := 12089862613341828257168213592571290607387215171071612545059584235539970) (p := 92381289959635186771472455900602697222343468202835485356381288284044653714678744854261131935255971333238892965085286208221446696353069276164) (by decide +kernel)

/-! ### Finite exclusions

A `Tree` is a case analysis on the colours of chosen points, whose leaves name an explicit
forbidden solution (or, for `k`, observe that no green sum can land on a green point).
`Tree.check` validates such a tree and `Tree.sound` proves the validation correct.
The trees were generated by `compute/tree.py`; nothing about the generator is trusted. -/

inductive Tree where
  | s (x y : ℕ)
  | g (x y z : ℕ)
  | k
  | n (x : ℕ) (red blue green : Tree)

/-- Bit mask of the sums of `j` points satisfying `p`. -/
def reach (p : ℕ → Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (List.range (n+1)).foldl
      (fun a i => if p i then a ||| (reach p n j <<< i) else a) 0

def closed (p : ℕ → Bool) (k n : ℕ) : Bool :=
  (List.range (n+1)).all fun i => !(p i && (reach p n k).testBit i)

def Tree.check (k n : ℕ) (e : Bool) : Tree → ℕ → ℕ → ℕ → Bool
  | .s x y, r, b, _ => (r.testBit x && r.testBit y && r.testBit (x+y)) ||
      (b.testBit x && b.testBit y && b.testBit (x+y))
  | .g x y z, _, _, w => w.testBit x && w.testBit y && w.testBit z &&
      w.testBit (x+y+(k-2)*z)
  | .k, r, b, _ => e && closed (fun i => Nat.ble 1 i && (!r.testBit i && !b.testBit i)) k n
  | .n x tr tb tg, r, b, w => Nat.ble 1 x && Nat.ble x n &&
      tr.check k n e (r ||| 1 <<< x) b w && tb.check k n e r (b ||| 1 <<< x) w &&
      tg.check k n e r b (w ||| 1 <<< x)

lemma foldl_bit (p : ℕ → Bool) (m t : ℕ) (l : List ℕ) (a : ℕ)
    (h : a.testBit t = true ∨ ∃ i ∈ l, p i = true ∧ (m <<< i).testBit t = true) :
    (l.foldl (fun a i => if p i then a ||| (m <<< i) else a) a).testBit t = true := by
  induction l generalizing a with
  | nil => simpa using h
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | ⟨i, hi, hp, hb⟩
    · left
      split
      · rw [Nat.testBit_or, h, Bool.true_or]
      · exact h
    · rcases List.mem_cons.mp hi with rfl | hi
      · left
        rw [ite_eq_left hp, Nat.testBit_or, hb, Bool.or_true]
      · exact Or.inr ⟨i, hi, hp, hb⟩

lemma reach_sum (p : ℕ → Bool) (n : ℕ) : ∀ (j : ℕ) (x : Fin j → Point n),
    (∀ i, p (x i).val = true) → (reach p n j).testBit (∑ i, (x i).val) = true
  | 0, _, _ => by simp [reach]
  | j+1, x, hx => by
    rw [Fin.sum_univ_succ, reach]
    apply foldl_bit
    refine Or.inr ⟨(x 0).val, List.mem_range.mpr (Nat.lt_succ_of_le (x 0).property.2),
      hx 0, ?_⟩
    have := reach_sum p n j (fun i => x i.succ) (fun i => hx i.succ)
    rw [Nat.testBit_shiftLeft]
    simpa using this

def Known {n : ℕ} (c : Colouring n) (a : Colour) (m : ℕ) : Prop :=
  ∀ i, m.testBit i = true → ∃ h : i ∈ Set.Icc 1 n, c ⟨i, h⟩ = a

lemma Known.insert {n : ℕ} {c : Colouring n} {a : Colour} {m x : ℕ} (hm : Known c a m)
    (hx : x ∈ Set.Icc 1 n) (hc : c ⟨x, hx⟩ = a) : Known c a (m ||| 1 <<< x) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact hm i hi
  · have : i = x := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
      exact (of_decide_eq_true hi).symm
    subst this
    exact ⟨hx, hc⟩

lemma Known.sum {n : ℕ} {c : Colouring n} {a : Colour} {m x y : ℕ} (hm : Known c a m)
    (hf : sumFree c a) (hx : m.testBit x = true) (hy : m.testBit y = true)
    (ht : m.testBit (x+y) = true) : False := by
  obtain ⟨_, cx⟩ := hm x hx
  obtain ⟨_, cy⟩ := hm y hy
  obtain ⟨_, ct⟩ := hm _ ht
  exact hf _ _ _ cx cy ct rfl

lemma Tree.sound {k n : ℕ} {e : Bool} {c : Colouring n} (hc : restricted k n c) :
    ∀ (t : Tree) (r b w : ℕ), t.check k n e r b w = true →
      Known c .red r → Known c .blue b → Known c .green w → e = true ∧ full k n c
  | .s x y, r, b, w, h, hr, hb, _ => by
    simp only [Tree.check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact (hr.sum hc.1 h1 h2 h3).elim
    · exact (hb.sum hc.2.1 h1 h2 h3).elim
  | .g x y z, r, b, w, h, _, _, hg => by
    simp only [Tree.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨_, cx⟩ := hg x h1
    obtain ⟨_, cy⟩ := hg y h2
    obtain ⟨_, cz⟩ := hg z h3
    obtain ⟨_, ct⟩ := hg _ h4
    exact (hc.2.2 _ _ _ _ cx cy cz ct rfl).elim
  | .k, r, b, w, h, hr, hb, _ => by
    rw [Tree.check, Bool.and_eq_true] at h
    refine ⟨h.1, hc.1, hc.2.1, ?_⟩
    intro x t hx ht he
    have free (i : Point n) (hi : c i = .green) :
        (Nat.ble 1 i.val && (!r.testBit i.val && !b.testBit i.val)) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      refine ⟨Nat.ble_eq_true_of_le i.property.1, ?_⟩
      constructor <;> apply Bool.eq_false_iff.mpr <;> intro hh
      · obtain ⟨_, q⟩ := hr _ hh
        exact absurd (hi.symm.trans q) (by decide)
      · obtain ⟨_, q⟩ := hb _ hh
        exact absurd (hi.symm.trans q) (by decide)
    have key := reach_sum (fun i => Nat.ble 1 i && (!r.testBit i && !b.testBit i)) n k x
      (fun i => free _ (hx i))
    rw [he] at key
    have := List.all_eq_true.mp h.2 t.val
      (List.mem_range.mpr (Nat.lt_succ_of_le t.property.2))
    beta_reduce at this
    rw [key, free t ht] at this
    exact absurd this (by decide)
  | .n x tr tb tg, r, b, w, h, hr, hb, hg => by
    simp only [Tree.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hx : x ∈ Set.Icc 1 n := ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    cases q : c ⟨x, hx⟩ with
    | red => exact Tree.sound hc tr _ _ _ h3 (hr.insert hx q) hb hg
    | blue => exact Tree.sound hc tb _ _ _ h4 hr (hb.insert hx q) hg
    | green => exact Tree.sound hc tg _ _ _ h5 hr hb (hg.insert hx q)

lemma known_zero {n : ℕ} (c : Colouring n) (a : Colour) : Known c a 0 := by
  intro i hi
  simp at hi

lemma Tree.excludes {k n : ℕ} (t : Tree) (h : t.check k n false 0 0 0 = true) :
    ¬ ∃ c, restricted k n c := fun ⟨c, hc⟩ =>
  absurd (Tree.sound hc t 0 0 0 h (known_zero c _) (known_zero c _) (known_zero c _)).1
    (by decide)

lemma Tree.upgrades {k n : ℕ} (t : Tree) (h : t.check k n true 0 0 0 = true)
    (c : Colouring n) (hc : restricted k n c) : full k n c :=
  (Tree.sound hc t 0 0 0 h (known_zero c _) (known_zero c _) (known_zero c _)).2

def tree10_86_0 : Tree :=
  .n 58 (.n 60 (.s 2 58) (.n 50 (.s 8 50) (.s 10 50) (.n 5 (.n 56 (.s 2 56) (.s 4 56) (.n 3 (.s 2
  3) (.s 1 3) (.n 13 (.s 5 8) (.n 16 (.s 8 8) (.n 29 (.s 29 29) (.s 13 16) (.g 3 29 3)) (.g 16 16
  3)) (.g 13 13 3)))) (.s 1 4) (.g 5 5 5))) (.g 6 6 6)) (.n 3 (.n 5 (.s 2 3) (.s 1 4) (.n 59 (.n
  51 (.s 8 51) (.n 50 (.n 52 (.s 2 50) (.s 1 51) (.g 6 6 5)) (.s 1 50) (.g 5 5 5)) (.g 5 6 5)) (.s
  1 58) (.g 5 6 6))) (.s 1 3) (.n 54 (.n 57 (.n 62 (.s 8 54) (.s 4 58) (.n 11 (.n 19 (.s 8 11) (.n
  59 (.s 2 57) (.s 1 58) (.n 5 (.n 7 (.s 2 5) (.n 9 (.s 2 9) (.s 1 9) (.n 68 (.s 11 57) (.s 10 58)
  (.n 17 (.n 38 (.n 22 (.s 5 17) (.n 36 (.s 2 36) (.s 22 36) (.g 3 9 3)) (.g 22 22 3)) (.s 19 19)
  (.g 6 38 3)) (.s 7 10) (.g 3 17 6)))) (.g 7 7 6)) (.s 1 4) (.g 5 6 6))) (.g 19 19 3)) (.s 1 10)
  (.g 3 11 6))) (.s 1 57) (.g 3 6 6)) (.s 4 54) (.g 3 3 6))) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 7
  (.s 2 5) (.n 17 (.n 9 (.s 8 9) (.s 1 9) (.n 25 (.s 8 17) (.n 15 (.s 2 15) (.s 10 15) (.n 19 (.s
  2 17) (.n 12 (.s 5 12) (.s 7 12) (.n 22 (.s 5 17) (.n 14 (.n 31 (.s 14 17) (.n 30 (.n 60 (.s 30
  30) (.n 85 (.n 32 (.s 2 30) (.s 1 31) (.n 59 (.n 68 (.s 17 68) (.n 71 (.s 14 71) (.n 69 (.n 75
  (.n 78 (.n 39 (.s 30 39) (.n 38 (.s 8 30) (.s 1 38) (.n 77 (.s 2 75) (.n 26 (.s 26 59) (.s 1 25)
  (.n 76 (.s 2 76) (.s 1 76) (.g 26 26 3))) (.g 15 38 3))) (.g 3 12 3)) (.s 7 71) (.g 15 15 6))
  (.s 4 71) (.g 12 15 6)) (.s 1 68) (.g 6 15 6)) (.g 15 32 3)) (.g 12 32 3)) (.s 1 59) (.g 3 32
  3))) (.s 25 60) (.g 3 58 3)) (.g 3 9 6)) (.s 1 30) (.g 3 3 3)) (.g 3 31 3)) (.s 4 10) (.n 41 (.n
  50 (.n 33 (.s 8 33) (.n 52 (.s 2 50) (.s 19 33) (.g 14 14 3)) (.g 3 6 3)) (.s 25 25) (.g 12 14
  3)) (.s 19 22) (.g 3 14 3))) (.g 12 22 3))) (.g 15 19 3))) (.g 9 25 3))) (.s 7 10) (.g 17 17 3))
  (.g 3 7 6))) (.s 1 4) (.g 5 5 6))

def tree10_86_1 : Tree :=
  .n 36 (.n 44 (.s 8 36) (.n 45 (.s 5 40) (.s 1 44) (.n 18 (.s 18 18) (.n 72 (.s 36 36) (.n 48 (.s
  8 40) (.s 4 44) (.n 14 (.n 12 (.s 2 12) (.n 30 (.n 28 (.s 2 28) (.s 28 44) (.n 62 (.n 76 (.s 14
  62) (.s 4 72) (.n 26 (.s 14 26) (.s 18 26) (.g 26 26 3))) (.s 18 44) (.g 10 28 3))) (.s 12 18)
  (.g 3 3 3)) (.g 12 12 3)) (.s 4 14) (.g 10 14 3))) (.g 3 45 3)) (.g 3 18 3))) (.g 10 10 3)) (.n
  37 (.n 32 (.s 5 32) (.s 4 32) (.n 35 (.s 2 35) (.s 1 35) (.n 7 (.s 2 5) (.n 6 (.s 2 6) (.s 1 6)
  (.n 29 (.s 8 29) (.s 7 29) (.n 80 (.s 40 40) (.n 44 (.n 81 (.s 37 44) (.s 1 80) (.n 22 (.s 22
  22) (.n 23 (.n 60 (.s 23 37) (.n 61 (.n 56 (.s 5 56) (.s 4 56) (.g 3 29 3)) (.s 1 60) (.g 3 10
  6)) (.g 6 6 6)) (.s 1 22) (.g 10 23 6)) (.g 22 35 3))) (.s 36 44) (.g 10 10 3)) (.g 3 29 6))))
  (.n 38 (.s 2 38) (.n 76 (.n 39 (.s 2 37) (.s 1 38) (.n 74 (.s 2 74) (.s 36 38) (.n 18 (.n 19 (.s
  18 19) (.s 19 19) (.n 6 (.s 2 6) (.n 12 (.n 30 (.s 12 18) (.s 6 30) (.g 3 3 3)) (.s 6 6) (.g 3
  12 3)) (.g 7 19 6))) (.s 18 18) (.g 18 32 3)))) (.s 38 38) (.g 10 10 7)) (.g 7 7 3))))) (.s 1
  36) (.g 3 10 3)) (.n 6 (.s 2 6) (.n 7 (.s 2 5) (.s 1 6) (.n 38 (.s 2 38) (.n 34 (.n 37 (.n 44
  (.n 32 (.s 2 32) (.s 6 32) (.n 42 (.s 2 40) (.s 4 38) (.n 39 (.s 2 37) (.s 1 38) (.n 12 (.n 9
  (.n 11 (.s 2 9) (.n 15 (.n 59 (.s 15 44) (.n 17 (.s 2 15) (.s 6 11) (.n 48 (.s 8 40) (.s 11 48)
  (.g 7 17 3))) (.g 3 32 3)) (.s 4 11) (.g 3 15 3)) (.g 7 11 3)) (.n 15 (.n 30 (.s 15 15) (.n 59
  (.s 15 44) (.n 13 (.s 2 13) (.s 4 9) (.n 50 (.n 62 (.s 12 50) (.n 29 (.s 5 29) (.s 1 29) (.n 56
  (.s 12 44) (.s 6 56) (.g 3 29 3))) (.g 3 3 7)) (.s 9 50) (.g 13 13 3))) (.g 3 32 3)) (.g 3 3 3))
  (.s 6 9) (.g 3 15 3)) (.g 3 9 3)) (.s 6 6) (.g 3 12 3))))) (.s 6 38) (.g 10 10 3)) (.s 1 37) (.g
  3 10 3)) (.s 4 34) (.g 3 7 3)) (.g 7 7 3))) (.g 6 6 3))

def tree10_86_2 : Tree :=
  .n 3 (.s 2 3) (.s 1 3) (.n 40 tree10_86_1 (.n 44 (.n 36 (.s 8 36) (.s 4 36) (.n 6 (.s 2 6) (.n
  39 (.s 5 39) (.s 1 39) (.n 7 (.s 2 5) (.s 1 6) (.n 34 (.n 46 (.s 2 44) (.s 6 40) (.n 9 (.n 11
  (.s 2 9) (.n 15 (.n 19 (.s 15 19) (.n 30 (.s 15 15) (.s 11 19) (.g 3 3 3)) (.g 3 19 3)) (.s 4
  11) (.g 7 15 3)) (.g 11 11 3)) (.n 15 (.n 19 (.s 15 19) (.n 30 (.s 15 15) (.n 38 (.n 11 (.n 70
  (.n 76 (.s 38 38) (.n 62 (.s 8 62) (.n 77 (.n 66 (.s 11 66) (.s 4 62) (.g 3 39 3)) (.s 1 76) (.g
  7 46 3)) (.g 3 3 7)) (.g 10 10 7)) (.s 30 40) (.g 7 39 3)) (.s 11 19) (.g 11 11 3)) (.s 19 19)
  (.g 7 7 3)) (.g 3 3 3)) (.g 3 19 3)) (.s 6 9) (.g 7 15 3)) (.g 3 9 3))) (.s 6 34) (.g 3 7 3))))
  (.g 6 6 3))) (.s 4 40) (.g 10 10 3)) (.n 6 (.s 2 6) (.n 13 (.s 5 8) (.n 7 (.s 2 5) (.s 1 6) (.n
  9 (.n 14 (.s 5 9) (.s 1 13) (.n 17 (.s 8 9) (.s 4 13) (.n 30 (.n 38 (.s 8 30) (.n 76 (.n 67 (.s
  9 67) (.n 71 (.s 5 71) (.s 4 67) (.g 7 40 3)) (.g 3 40 3)) (.s 38 38) (.g 3 17 7)) (.g 7 7 3))
  (.n 34 (.n 26 (.s 8 26) (.s 4 26) (.n 60 (.n 51 (.s 9 51) (.n 52 (.s 8 52) (.s 1 51) (.g 14 14
  3)) (.g 10 17 3)) (.s 30 30) (.g 10 26 3))) (.s 4 30) (.g 3 7 3)) (.g 3 3 3)))) (.s 4 9) (.g 7 9
  3))) (.g 3 13 3)) (.g 6 10 3)))

def tree10_86_3 : Tree :=
  .n 18 (.n 15 (.s 7 8) (.s 1 14) (.n 13 (.n 20 (.s 2 18) (.s 6 14) (.n 72 (.s 8 64) (.n 36 (.s 18
  18) (.s 36 36) (.n 86 (.n 66 (.s 2 64) (.s 6 66) (.n 11 (.s 2 11) (.n 16 (.s 2 16) (.n 21 (.s 8
  13) (.n 73 (.s 13 73) (.s 1 72) (.n 28 (.n 22 (.s 22 64) (.s 1 21) (.n 3 (.n 77 (.s 13 64) (.n
  82 (.s 18 64) (.n 81 (.n 83 (.s 2 81) (.s 1 82) (.n 17 (.s 17 64) (.s 1 16) (.n 62 (.s 2 62) (.n
  31 (.s 3 28) (.s 31 31) (.n 12 (.n 76 (.s 12 64) (.s 1 76) (.g 5 31 5)) (.s 1 11) (.g 12 31 5)))
  (.g 5 17 5)))) (.s 1 81) (.g 5 36 5)) (.g 20 22 5)) (.g 15 22 5)) (.s 1 3) (.g 20 22 3))) (.s 14
  14) (.g 5 28 5))) (.g 5 21 5)) (.g 10 16 5)) (.g 11 15 5))) (.s 14 72) (.g 10 36 5))) (.n 16 (.s
  2 16) (.n 17 (.n 22 (.n 30 (.s 8 22) (.s 14 16) (.n 3 (.n 32 (.s 32 32) (.s 16 16) (.n 77 (.s 13
  64) (.n 82 (.s 18 64) (.n 61 (.s 3 61) (.s 16 61) (.n 11 (.s 2 11) (.n 27 (.n 81 (.s 17 64) (.s
  1 81) (.n 9 (.s 2 7) (.n 36 (.s 18 18) (.n 23 (.n 50 (.s 23 27) (.s 14 36) (.g 5 5 5)) (.s 9 14)
  (.g 5 23 5)) (.g 5 36 5)) (.g 9 32 5))) (.s 11 16) (.g 5 27 5)) (.g 10 11 5))) (.g 10 32 5)) (.g
  5 32 5))) (.s 1 3) (.g 3 3 3))) (.s 6 16) (.g 10 22 5)) (.s 1 16) (.g 15 17 5)) (.g 16 16 5))))
  (.s 1 13) (.g 13 15 5))) (.s 4 14) (.g 10 18 5)

def tree10_86_4 : Tree :=
  .n 68 (.n 60 (.s 8 60) (.n 56 (.s 8 56) (.s 4 56) (.n 6 (.s 2 6) (.n 66 (.s 2 64) (.s 6 60) (.n
  7 (.n 16 (.s 8 8) (.n 15 (.s 7 8) (.s 1 15) (.n 70 (.s 2 68) (.n 32 (.s 32 32) (.s 16 16) (.n 3
  (.n 11 (.s 3 8) (.n 76 (.s 8 68) (.s 6 70) (.n 9 (.s 2 7) (.n 13 (.n 18 (.n 50 (.s 18 50) (.n 82
  (.s 18 64) (.n 81 (.s 13 68) (.s 1 81) (.n 36 (.s 18 18) (.n 86 (.s 18 68) (.s 4 82) (.n 14 (.s
  7 7) (.s 14 36) (.g 14 32 5))) (.g 5 36 5))) (.g 10 32 5)) (.g 5 5 5)) (.s 9 9) (.g 18 18 5))
  (.s 4 9) (.g 13 13 5)) (.n 17 (.n 81 (.s 17 64) (.s 11 70) (.g 9 32 5)) (.s 1 16) (.g 9 17 5))))
  (.g 5 11 5)) (.s 1 3) (.g 3 5 3))) (.g 15 15 5))) (.g 10 16 5)) (.s 1 6) (.g 5 5 7))) (.g 6 10
  5))) (.g 10 10 5)) (.n 72 (.s 8 64) (.s 4 68) (.n 16 (.s 8 8) (.n 32 (.s 32 32) (.s 16 16) (.n 3
  (.n 67 (.s 3 64) (.s 1 67) (.n 17 (.n 15 (.s 2 15) (.s 1 15) (.n 12 (.n 34 (.s 17 17) (.s 34 34)
  (.n 84 (.n 82 (.s 2 82) (.n 14 (.s 2 12) (.s 14 68) (.n 86 (.s 2 84) (.s 4 82) (.g 14 32 5)))
  (.g 10 32 5)) (.s 16 68) (.g 10 34 5))) (.s 4 12) (.g 12 15 5))) (.s 1 16) (.g 10 17 5))) (.s 1
  3) (.g 3 5 3))) (.g 16 16 5))) (.n 6 (.s 2 6) (.n 7 (.n 14 (.s 7 7) tree10_86_3 (.g 14 14 5))
  (.s 1 6) (.g 5 7 7)) (.g 10 10 6))

def tree10_86_5 : Tree :=
  .n 78 (.n 70 (.s 8 70) (.n 75 (.s 3 75) (.n 85 (.s 7 78) (.n 56 (.s 22 56) (.s 14 56) (.n 11 (.s
  3 8) (.n 27 (.n 66 (.s 12 66) (.s 4 66) (.n 13 (.n 76 (.s 2 76) (.s 1 75) (.n 18 (.n 31 (.s 13
  18) (.n 50 (.n 86 (.s 8 78) (.s 1 85) (.n 23 (.s 23 27) (.s 4 19) (.g 23 23 5))) (.s 19 31) (.g
  5 5 5)) (.g 5 31 5)) (.s 1 18) (.g 18 18 5))) (.s 1 13) (.g 13 13 5))) (.s 11 16) (.g 5 27 5))
  (.g 5 11 5))) (.g 15 30 5)) (.g 5 30 5)) (.g 5 25 5)) (.n 39 (.s 17 22) (.s 39 39) (.n 84 (.n 62
  (.s 22 62) (.s 16 62) (.n 11 (.s 3 8) (.n 27 (.n 82 (.s 2 82) (.s 1 82) (.n 13 (.n 21 (.s 8 13)
  (.n 37 (.n 50 (.s 13 37) (.n 74 (.s 37 37) (.s 4 74) (.n 29 (.s 2 27) (.s 21 29) (.g 5 29 5)))
  (.g 5 5 5)) (.s 16 21) (.g 5 37 5)) (.g 21 21 5)) (.s 1 13) (.n 29 (.s 2 27) (.n 58 (.n 50 (.s 8
  50) (.n 66 (.s 8 58) (.s 16 50) (.g 13 13 5)) (.g 5 5 5)) (.s 29 29) (.g 5 13 5)) (.g 13 29
  5)))) (.s 11 16) (.g 5 27 5)) (.g 11 11 5))) (.s 1 83) (.g 5 39 5))) (.n 13 (.n 23 (.n 33 (.n 50
  (.s 17 33) (.n 55 (.s 22 33) (.n 31 (.s 2 31) (.s 19 31) (.n 34 (.s 12 22) (.s 16 34) (.n 79 (.n
  76 (.s 3 76) (.n 60 (.n 27 (.s 27 33) (.n 56 (.s 23 33) (.s 1 55) (.n 11 (.s 2 11) (.s 11 16)
  (.g 5 11 5))) (.g 5 27 5)) (.s 16 60) (.g 5 15 5)) (.g 5 31 5)) (.s 4 79) (.g 5 34 5)))) (.g 5
  10 5)) (.g 5 5 5)) (.s 14 19) (.g 5 33 5)) (.s 4 19) (.g 15 23 5)) (.s 1 13) (.g 13 25 5))

def tree10_86_6 : Tree :=
  .n 83 (.n 75 (.s 8 75) (.n 80 (.s 3 80) (.n 71 (.s 12 71) (.s 4 71) (.n 7 (.n 19 (.s 7 12) (.n
  86 (.s 3 83) (.s 6 80) (.n 23 (.n 60 (.s 23 60) (.n 41 (.n 76 (.s 7 76) (.s 1 75) (.n 18 (.s 18
  23) (.s 1 18) (.g 18 18 5))) (.s 19 41) (.g 5 41 5)) (.g 5 15 5)) (.s 4 19) (.g 23 23 5))) (.g 5
  19 5)) (.s 1 6) (.g 5 10 7))) (.g 20 20 5)) (.g 15 20 5)) (.n 72 (.n 60 (.s 12 60) (.n 70 (.s 2
  70) (.n 75 (.s 3 72) (.n 80 (.s 8 72) (.n 69 (.s 3 69) (.s 1 69) (.n 24 (.s 12 12) (.n 74 (.s 2
  72) (.s 1 74) (.n 84 (.s 12 72) (.s 1 83) (.n 36 (.s 36 36) (.s 24 36) (.n 81 (.n 79 (.s 2 79)
  (.s 1 79) (.n 11 (.s 3 8) (.n 17 (.n 22 (.n 39 (.s 17 22) (.n 50 (.s 22 50) (.s 11 39) (.g 5 5
  5)) (.g 5 39 5)) (.s 11 11) (.g 22 22 5)) (.s 6 11) (.g 17 17 5)) (.n 28 (.n 56 (.s 28 28) (.s 4
  56) (.g 5 11 5)) (.s 4 24) (.g 11 28 5)))) (.s 1 80) (.g 5 36 5))))) (.g 5 24 5))) (.g 20 20 5))
  (.g 15 20 5)) (.g 10 20 5)) (.g 5 15 5)) (.n 11 (.s 3 8) (.s 11 72) (.n 66 (.n 71 (.n 58 (.s 8
  58) (.s 14 58) (.n 7 (.n 69 (.s 2 69) (.s 14 69) (.n 24 (.s 12 12) (.n 78 (.s 7 71) (.s 6 72)
  (.n 33 (.s 33 33) (.s 9 24) (.g 5 33 5))) (.g 5 24 5))) (.s 1 6) (.g 7 11 5))) (.s 1 71) (.g 11
  20 5)) (.s 6 66) (.g 11 15 5))) (.n 16 (.s 8 8) (.n 17 (.n 22 (.n 19 (.s 2 17) (.n 25 (.s 3 22)
  (.s 6 19) (.n 7 (.n 30 (.s 8 22) (.s 14 16) tree10_86_5) (.s 1 6) (.g 7 25 5))) (.g 5 19 5)) (.s
  6 16) (.g 10 22 5)) (.s 1 16) (.g 15 17 5)) (.g 16 16 5))) (.n 7 (.n 23 (.n 28 (.n 19 (.s 7 12)
  (.n 33 (.n 38 (.n 50 (.s 12 38) (.n 25 (.s 2 23) (.s 6 19) (.n 18 (.n 31 (.s 2 31) (.s 19 31)
  (.n 76 (.s 38 38) (.n 56 (.s 18 38) (.s 6 50) (.n 11 (.s 3 8) (.n 65 (.n 26 (.s 2 26) (.s 26 50)
  (.n 71 (.s 33 38) (.n 60 (.n 67 (.s 2 65) (.s 4 67) (.n 22 (.s 22 38) (.s 11 11) (.g 5 22 5)))
  (.s 11 60) (.g 5 15 5)) (.g 5 26 5))) (.s 11 65) (.g 5 20 5)) (.g 5 11 5))) (.g 5 31 5))) (.s 1
  18) (.g 18 25 5))) (.g 5 5 5)) (.s 19 19) (.g 5 38 5)) (.s 14 19) (.g 10 33 5)) (.g 5 19 5)) (.s
  14 14) (.g 15 28 5)) (.s 9 14) (.g 20 23 5)) (.s 1 6) (.g 7 20 7))

def tree10_86_7 : Tree :=
  .n 1 (.s 1 1) (.n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) tree10_86_0) (.n 5 tree10_86_2 (.s 1 4)
  (.n 64 tree10_86_4 (.n 60 (.n 68 (.s 8 60) (.s 4 64) (.n 6 (.s 2 6) (.n 7 (.n 14 (.s 7 7) (.n 18
  (.n 50 (.n 58 (.s 2 58) (.s 6 58) (.n 13 (.n 9 (.s 2 7) (.n 55 (.n 15 (.s 2 13) (.s 1 14) (.n 3
  (.n 70 (.n 78 (.s 8 70) (.s 14 64) (.n 28 (.n 32 (.s 18 32) (.s 32 32) (.n 77 (.s 7 70) (.n 83
  (.s 13 70) (.s 6 77) (.n 11 (.s 2 11) (.n 12 (.n 19 (.s 7 12) (.n 38 (.s 12 38) (.s 19 19) (.g 5
  38 5)) (.g 19 19 5)) (.s 1 11) (.n 26 (.s 2 26) (.n 31 (.s 3 28) (.n 57 (.s 2 55) (.s 26 31) (.g
  5 12 5)) (.g 12 31 5)) (.g 12 26 5))) (.g 11 32 5))) (.g 5 32 5))) (.s 14 14) (.g 10 28 5))) (.s
  6 64) (.g 15 15 5)) (.s 1 3) (.g 3 15 5))) (.s 9 55) (.g 5 10 5)) (.g 9 9 5)) (.s 1 13) (.g 5 13
  5))) (.s 14 50) (.g 5 5 5)) (.s 4 14) (.g 10 18 5)) (.g 14 14 5)) (.s 1 6) (.g 5 7 7)) (.g 10 10
  6))) (.s 4 60) (.g 10 10 5)) (.n 6 (.s 2 6) (.n 12 (.n 14 (.s 2 12) (.n 20 (.s 8 12) (.s 6 14)
  (.n 3 (.n 15 (.s 3 12) (.s 1 14) (.n 9 (.s 3 9) tree10_86_6 (.g 9 15 5))) (.s 1 3) (.g 20 20
  3))) (.g 10 14 5)) (.s 6 6) (.g 12 12 5)) (.g 6 10 6))))) (.n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4
  6) (.n 20 (.n 5 (.n 15 (.s 5 15) (.n 25 (.s 5 20) (.s 10 15) (.n 11 (.n 16 (.s 5 11) (.n 19 (.s
  8 11) (.s 4 15) (.n 28 (.s 8 20) (.n 12 (.s 8 12) (.s 4 12) (.n 26 (.n 32 (.n 3 (.s 2 3) (.n 46
  (.s 20 26) (.n 52 (.s 20 32) (.n 50 (.n 55 (.s 5 50) (.s 3 52) (.g 1 6 6)) (.s 4 46) (.g 1 1 6))
  (.g 19 25 1)) (.g 19 19 1)) (.g 1 3 1)) (.s 4 28) (.g 12 12 1)) (.s 10 16) (.g 6 12 1))) (.g 1
  19 1))) (.g 1 16 1)) (.s 4 11) (.g 6 11 1))) (.g 1 6 1)) (.s 5 5) (.n 14 (.n 18 (.s 2 18) (.n 22
  (.s 2 20) (.s 4 18) (.n 36 (.n 50 (.s 14 36) (.n 46 (.n 54 (.s 8 46) (.s 4 50) (.g 1 5 6)) (.s 4
  46) (.g 1 5 5)) (.g 5 5 5)) (.s 18 18) (.g 6 22 1))) (.g 5 5 1)) (.s 4 10) (.g 1 5 1))) (.s 10
  10) (.g 6 6 1))) (.g 1 1 1))

def tree10_86_8 : Tree :=
  .n 14 (.n 7 (.s 7 7) (.n 28 (.s 14 14) (.n 6 (.n 56 (.n 50 (.s 6 50) (.n 3 (.s 3 3) (.s 1 3) (.n
  32 (.n 46 (.s 14 32) (.s 4 46) (.g 3 3 5)) (.s 4 28) (.g 3 5 3))) (.g 5 5 5)) (.s 28 28) (.g 8 8
  5)) (.s 1 6) (.g 6 6 8)) (.g 8 28 5)) (.g 5 7 8)) (.n 18 (.n 28 (.n 56 (.s 28 28) (.n 10 (.s 10
  18) (.s 4 10) (.n 60 (.n 26 (.s 2 26) (.n 58 (.s 2 58) (.n 82 (.n 84 (.s 2 82) (.s 26 58) (.g 10
  10 8)) (.s 26 56) (.g 8 10 8)) (.g 8 10 5)) (.g 10 26 5)) (.s 4 56) (.g 10 10 5))) (.g 8 8 5))
  (.s 14 14) (.g 8 28 5)) (.s 4 14) (.g 18 18 5)) (.n 51 (.n 53 (.s 2 51) (.n 49 (.s 2 49) (.s 4
  49) (.n 3 (.n 6 (.s 3 3) (.n 59 (.n 56 (.s 3 56) (.n 62 (.s 3 59) (.s 6 56) (.g 8 14 5)) (.g 8 8
  5)) (.s 6 53) (.g 5 14 5)) (.g 14 14 6)) (.s 1 3) (.g 3 49 3))) (.g 5 8 5)) (.n 50 (.n 52 (.s 2
  50) (.s 1 51) (.n 3 (.n 6 (.s 3 3) (.n 53 (.s 3 50) (.n 59 (.n 56 (.s 3 56) (.n 62 (.s 3 59) (.s
  6 56) (.g 8 14 5)) (.g 8 8 5)) (.s 6 53) (.g 5 14 5)) (.g 5 8 5)) (.g 6 6 5)) (.s 1 3) (.g 14 14
  3))) (.s 1 50) (.g 5 5 5)) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 28 (.n 26 (.s
  2 26) (.n 56 (.s 28 28) (.n 22 (.n 50 (.s 22 28) (.s 6 50) (.g 5 5 5)) (.s 4 22) (.g 14 22 5))
  (.g 8 8 5)) (.g 10 26 5)) (.n 56 (.n 53 (.s 3 53) (.n 59 (.s 3 56) (.s 6 53) (.g 5 14 5)) (.g 5
  8 5)) (.s 28 28) (.g 8 8 5)) (.g 8 28 5))) (.s 1 6) (.g 5 7 8)) (.g 5 6 5)) (.s 1 3) (.g 3 8
  5)))

def tree10_86_9 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 35 (.n 30 (.s 5 30) (.n 40 (.s 5 35) (.n 70 (.s 35 35) (.s 30
  40) (.g 3 3 8)) (.g 8 8 3)) (.g 3 3 3)) (.n 70 (.n 75 (.s 5 70) (.n 40 (.n 30 (.s 30 40) (.n 65
  (.s 5 65) (.s 30 35) (.n 38 (.s 2 38) (.n 42 (.s 2 40) (.s 4 38) (.n 15 (.n 74 (.n 10 (.s 5 5)
  (.n 69 (.s 5 69) (.n 9 (.n 68 (.s 2 68) (.s 1 68) (.n 36 (.n 34 (.s 2 34) (.s 1 34) (.n 7 (.s 2
  5) (.n 76 (.s 2 74) (.s 1 75) (.n 6 (.s 6 9) (.s 1 6) (.g 6 6 8))) (.g 3 7 3))) (.s 1 35) (.g 8
  36 3))) (.s 1 9) (.g 9 9 3)) (.g 3 42 3)) (.g 8 10 3)) (.s 1 74) (.g 8 42 3)) (.s 15 15) (.g 3
  15 3))) (.g 3 38 3))) (.g 3 3 3)) (.s 35 40) (.g 8 8 3)) (.g 3 8 8)) (.s 35 35) (.g 3 3 8)) (.g
  3 8 3))) (.s 1 4) (.n 76 (.n 74 (.s 2 74) (.n 78 (.s 2 76) (.s 4 74) (.n 3 (.n 6 (.s 3 3) (.n 7
  (.n 80 (.n 9 (.s 2 7) (.n 73 (.s 3 73) (.s 1 73) (.n 10 (.s 3 7) (.s 1 9) (.n 82 (.s 2 80) (.n
  83 (.s 3 80) (.s 1 82) (.n 14 (.s 7 7) (.n 23 (.n 25 (.s 2 23) (.n 11 (.n 20 (.s 3 20) (.s 6 14)
  (.n 13 (.s 2 11) (.s 1 13) (.g 13 20 5))) (.s 11 14) (.g 8 11 8)) (.g 8 25 5)) (.s 9 14) (.g 10
  23 5)) (.g 5 14 8))) (.g 8 10 8)))) (.g 5 9 8)) (.s 6 74) (.g 8 8 8)) (.s 1 6) (.g 7 7 8)) (.g 6
  8 8)) (.s 1 3) (.n 37 (.n 70 (.n 33 (.s 33 37) (.n 34 (.n 32 (.s 2 32) (.s 1 32) (.g 3 5 3)) (.s
  1 33) (.g 5 5 3)) (.g 5 33 5)) (.s 4 70) (.g 3 3 8)) (.s 37 37) (.g 5 8 3)))) (.g 5 5 8)) (.n 77
  (.n 80 (.n 75 (.s 2 75) (.s 1 75) (.n 3 (.s 3 77) (.s 1 3) (.g 3 8 8))) (.s 4 76) (.g 8 8 8))
  (.s 1 76) (.g 5 8 8)) tree10_86_8)

def tree10_86_10 : Tree :=
  .n 12 (.n 10 (.s 2 10) (.n 24 (.s 12 12) (.n 6 (.s 6 6) (.s 4 6) (.n 20 (.n 14 (.s 2 12) (.s 4
  10) (.n 5 (.n 28 (.n 15 (.s 5 15) (.n 30 (.s 2 28) (.s 15 15) (.g 8 14 1)) (.g 1 6 1)) (.s 4 24)
  (.g 6 14 1)) (.s 5 5) (.g 1 5 1))) (.s 4 20) (.g 6 6 1))) (.g 8 8 1)) (.g 1 1 1)) (.n 24 (.n 22
  (.s 2 22) (.n 10 (.n 26 (.s 2 24) (.s 4 22) (.n 34 (.s 10 24) (.s 12 22) (.n 18 (.n 9 (.s 9 9)
  (.n 3 (.n 13 (.s 3 10) (.s 4 9) (.g 13 13 1)) (.s 3 9) (.g 1 1 3)) (.g 9 9 1)) (.s 4 18) (.g 8
  18 1)))) (.s 10 12) (.g 1 1 1)) (.n 6 (.n 3 (.s 3 3) (.n 7 (.n 13 (.s 6 7) (.n 17 (.s 7 17) (.s
  4 13) (.g 1 8 1)) (.g 1 13 1)) (.s 3 4) (.g 7 7 1)) (.n 26 (.s 2 24) (.n 30 (.s 6 24) (.s 4 26)
  (.g 3 3 3)) (.g 1 1 3))) (.s 6 6) (.g 6 8 1))) (.s 12 12) (.g 8 8 1)) (.n 14 (.n 28 (.s 14 14)
  (.n 24 (.n 32 (.n 10 (.s 10 14) (.n 18 (.s 14 18) (.s 10 18) (.n 38 (.s 14 24) (.s 10 28) (.g 12
  18 1))) (.g 1 1 1)) (.s 4 28) (.g 12 12 1)) (.s 4 24) (.g 8 8 1)) (.g 8 12 1)) (.n 10 (.n 28 (.n
  18 (.s 10 18) (.s 4 14) (.n 38 (.s 10 28) (.n 24 (.n 34 (.s 10 24) (.s 4 34) (.g 8 18 1)) (.s 14
  24) (.g 8 8 1)) (.g 12 18 1))) (.s 14 14) (.g 8 12 1)) (.s 4 10) (.g 1 1 1)) (.n 17 (.n 34 (.s
  17 17) (.n 30 (.n 28 (.s 2 28) (.n 32 (.s 2 30) (.s 4 28) (.g 12 12 1)) (.g 8 12 1)) (.s 4 30)
  (.g 8 14 1)) (.g 12 14 1)) (.n 34 (.n 32 (.s 2 32) (.n 36 (.s 2 34) (.s 4 32) (.g 14 14 1)) (.g
  12 12 1)) (.s 17 17) (.g 12 14 1)) (.g 1 8 1)))

def tree10_86_11 : Tree :=
  .n 6 (.n 25 (.s 6 19) (.s 5 20) (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.s 3 5) (.n 80 (.s 40 40) (.n 17
  (.s 2 17) (.s 3 17) (.n 85 (.n 66 (.s 19 66) (.n 61 (.n 65 (.n 79 (.s 6 79) (.s 1 79) (.n 83 (.s
  2 83) (.s 3 80) (.n 34 (.s 6 34) (.n 39 (.n 22 (.s 22 39) (.n 26 (.s 26 39) (.n 11 (.n 44 (.n 48
  (.n 46 (.s 2 44) (.s 20 26) (.n 86 (.n 43 (.s 43 43) (.n 47 (.s 39 47) (.n 50 (.s 2 48) (.s 3
  47) (.n 9 (.s 2 9) (.s 9 34) (.g 9 9 4))) (.g 4 47 4)) (.g 4 43 4)) (.s 20 66) (.g 8 46 4))) (.s
  22 26) (.g 8 8 4)) (.s 22 22) (.g 4 8 4)) (.s 11 11) (.g 4 11 8)) (.g 21 26 4)) (.g 22 25 4))
  (.s 5 34) (.g 8 39 4)) (.g 17 34 4)))) (.s 1 65) (.g 8 25 4)) (.s 5 61) (.g 4 25 4)) (.g 17 17
  4)) (.s 5 80) (.g 4 17 8))) (.g 8 8 8))) (.n 38 (.s 2 38) (.n 39 (.n 33 (.s 6 33) (.s 5 33) (.n
  37 (.s 2 37) (.s 1 37) (.n 10 (.n 9 (.s 9 10) (.n 30 (.s 10 30) (.n 49 (.s 10 39) (.n 60 (.n 68
  (.n 66 (.s 2 66) (.n 58 (.s 2 58) (.s 9 49) (.n 17 (.s 2 17) (.s 17 49) (.g 17 17 3))) (.g 21 21
  3)) (.s 30 38) (.g 3 33 4)) (.s 30 30) (.g 3 33 3)) (.g 4 21 3)) (.g 3 3 3)) (.g 4 9 3)) (.s 5
  5) (.g 3 10 3)))) (.s 1 38) (.g 3 4 4)) (.g 3 3 4)))) (.s 1 5) (.n 59 (.s 19 40) (.n 58 (.n 60
  (.s 2 58) (.s 1 59) (.g 6 6 6)) (.s 1 58) (.g 4 6 6)) (.g 6 21 4))

def tree10_86_12 : Tree :=
  .n 5 (.n 10 (.s 5 5) (.s 10 10) (.n 6 (.n 46 (.s 6 40) (.n 45 (.s 5 40) (.s 1 45) (.n 3 (.s 2 3)
  (.n 17 (.s 2 17) (.s 3 17) (.n 66 (.n 59 (.s 19 40) (.n 26 (.s 26 40) (.s 20 26) (.n 79 (.n 81
  (.s 2 79) (.n 84 (.s 5 79) (.s 3 81) (.g 26 26 4)) (.g 4 45 4)) (.s 20 59) (.g 21 26 4))) (.g 10
  17 4)) (.s 20 46) (.g 17 17 4))) (.g 3 10 4))) (.g 4 10 4)) (.n 3 (.s 2 3) (.s 3 3) (.n 38 (.s 2
  38) (.n 32 (.n 37 (.s 5 32) (.s 1 37) (.g 3 10 3)) (.s 6 32) (.g 4 4 3)) (.g 4 10 3))) (.n 42
  (.s 2 40) (.n 59 (.s 19 40) (.n 62 (.n 60 (.s 2 60) (.s 1 59) (.g 6 6 6)) (.s 20 42) (.g 4 10
  6)) (.g 6 21 4)) (.g 4 6 4)))) tree10_86_11 (.n 42 (.s 2 40) (.n 41 (.n 22 (.s 19 22) (.s 20 22)
  (.n 84 (.n 59 (.s 19 40) (.n 65 (.s 19 65) (.n 43 (.s 2 41) (.s 1 42) (.n 79 (.n 80 (.s 40 40)
  (.n 81 (.s 2 79) (.s 1 80) (.n 45 (.n 44 (.s 40 44) (.n 36 (.n 9 (.s 9 36) (.n 48 (.s 36 48) (.n
  50 (.n 74 (.n 57 (.n 37 (.s 37 37) (.n 7 (.s 7 50) (.s 7 37) (.g 4 7 4)) (.g 4 37 5)) (.s 9 48)
  (.g 4 21 4)) (.s 9 65) (.g 21 21 4)) (.s 9 50) (.g 5 5 5)) (.g 4 4 5)) (.g 4 5 9)) (.s 36 44)
  (.g 5 36 5)) (.g 5 44 4)) (.s 20 45) (.g 4 45 4))) (.g 5 43 4)) (.s 20 59) (.g 4 43 4))) (.g 4
  21 5)) (.g 5 22 4)) (.s 42 42) (.g 22 22 5))) (.s 1 41) (.g 4 5 4)) (.g 5 5 4))

def tree10_86_13 : Tree :=
  .n 57 (.n 55 (.s 2 55) (.n 54 (.s 2 54) (.s 1 54) (.n 3 (.n 6 (.s 3 3) (.s 1 5) (.n 60 (.s 3 57)
  (.s 5 55) (.g 6 6 6))) (.n 17 (.s 17 40) (.s 3 17) (.n 58 (.s 2 56) (.s 3 55) (.n 6 (.n 8 (.s 2
  6) (.s 3 5) (.n 59 (.s 2 57) (.n 80 (.s 40 40) (.n 50 (.s 6 50) (.s 5 50) (.n 10 (.n 66 (.s 10
  56) (.n 7 (.n 14 (.s 7 7) (.s 14 66) (.g 4 14 4)) (.s 7 59) (.g 7 19 4)) (.g 17 17 4)) (.s 5 5)
  (.g 8 10 4))) (.g 8 8 8)) (.g 8 19 4))) (.s 1 5) (.g 4 6 6)))) (.g 3 19 4))) (.g 4 19 4)) (.n 58
  (.s 2 56) (.s 1 57) (.n 6 (.n 62 (.s 6 56) (.s 5 57) (.n 15 (.n 13 (.s 2 13) (.n 7 (.n 26 (.n 22
  (.s 7 15) (.n 11 (.s 11 15) (.s 11 11) (.g 11 19 4)) (.g 4 22 4)) (.s 13 13) (.g 4 26 4)) (.s 7
  13) (.g 7 19 4)) (.g 13 13 4)) (.s 5 15) (.g 15 15 4))) (.s 1 5) (.g 4 6 6))) (.n 6 (.n 21 (.n
  15 (.s 6 15) (.s 5 15) (.n 10 (.n 62 (.s 6 56) (.n 66 (.s 10 56) (.n 31 (.s 10 21) (.s 31 31)
  (.n 67 (.n 82 (.n 3 (.s 3 3) (.n 46 (.s 6 40) (.s 20 46) (.n 65 (.s 2 65) (.s 1 65) (.n 8 (.s 2
  6) (.s 3 5) (.n 17 (.n 71 (.n 72 (.s 10 72) (.n 80 (.s 2 80) (.n 7 (.s 7 10) (.n 18 (.n 55 (.n
  23 (.s 2 21) (.s 3 20) (.n 74 (.s 18 56) (.n 73 (.s 2 71) (.s 1 72) (.n 37 (.s 18 37) (.s 37 37)
  (.g 4 37 4))) (.g 19 23 4))) (.s 7 55) (.g 4 19 4)) (.s 18 62) (.g 15 18 4)) (.g 7 7 4)) (.g 8 8
  8)) (.g 4 4 8)) (.s 5 66) (.g 8 31 4)) (.s 3 17) (.g 8 17 4))))) (.g 3 4 3)) (.s 20 62) (.g 19
  31 4)) (.s 1 66) (.g 4 31 4))) (.g 15 19 4)) (.g 15 15 4)) (.s 5 5) (.g 10 15 4))) (.s 1 20) (.g
  4 21 4)) (.s 1 5) (.g 6 19 4))

def tree10_86_14 : Tree :=
  .n 5 (.n 10 (.s 5 5) (.s 10 10) (.n 6 (.n 46 (.s 6 40) (.n 45 (.s 5 40) (.s 1 45) (.n 3 (.s 2 3)
  (.n 7 (.s 2 5) (.n 8 (.s 2 6) (.s 1 7) (.n 80 (.s 40 40) (.n 81 (.n 79 (.s 2 79) (.s 1 79) (.n
  39 (.n 37 (.s 2 37) (.n 44 (.s 5 39) (.s 7 37) (.g 4 8 4)) (.g 10 37 4)) (.s 7 39) (.g 8 39 4)))
  (.s 1 80) (.g 4 45 4)) (.g 8 8 8))) (.n 43 (.n 49 (.s 6 43) (.s 3 46) (.g 7 10 4)) (.s 3 43) (.g
  4 7 4))) (.g 3 10 4))) (.g 4 10 4)) (.n 3 (.s 2 3) (.s 3 3) (.n 38 (.s 2 38) (.n 32 (.n 37 (.s 5
  32) (.s 1 37) (.g 3 10 3)) (.s 6 32) (.g 4 4 3)) (.g 4 10 3))) (.n 42 (.s 2 40) (.n 62 (.n 57
  (.s 5 57) (.n 56 (.n 58 (.s 2 56) (.s 1 57) (.g 4 6 6)) (.s 1 56) (.g 4 4 6)) (.g 6 19 4)) (.s
  20 42) (.g 4 10 6)) (.g 4 6 4)))) (.n 56 tree10_86_13 (.n 55 (.n 15 (.s 15 40) (.s 5 15) (.n 51
  (.n 57 (.s 2 55) (.s 1 56) (.n 6 (.n 10 (.n 21 (.n 61 (.s 6 55) (.s 5 56) (.n 25 (.n 76 (.s 21
  55) (.s 20 56) (.n 8 (.s 2 6) (.n 3 (.s 3 3) (.s 3 5) (.n 26 (.s 25 26) (.n 30 (.s 10 30) (.s 26
  30) (.g 3 3 3)) (.g 26 26 3))) (.g 4 8 8))) (.s 5 20) (.g 4 25 4))) (.s 1 20) (.g 4 21 4)) (.s 5
  5) (.g 10 15 4)) (.s 1 5) (.g 6 19 4))) (.s 5 51) (.g 4 15 4))) (.s 1 55) (.g 4 19 4)) (.n 6 (.n
  12 (.s 6 6) (.n 8 (.s 2 6) (.s 8 12) (.n 80 (.s 40 40) (.n 7 (.n 13 (.s 6 7) (.s 1 12) (.n 11
  (.n 81 (.n 70 (.s 11 70) (.n 58 (.n 64 (.s 6 58) (.n 59 (.n 48 (.s 11 48) (.n 53 (.s 6 53) (.s 5
  48) (.g 8 13 4)) (.g 8 8 4)) (.s 5 59) (.g 8 19 4)) (.g 13 19 4)) (.s 12 58) (.g 13 13 4)) (.g
  19 19 4)) (.s 1 80) (.g 4 13 8)) (.s 1 11) (.g 11 13 4))) (.s 5 7) (.n 17 (.n 75 (.n 46 (.s 6
  40) (.n 58 (.s 17 58) (.s 12 46) (.g 7 19 4)) (.g 7 7 4)) (.s 5 75) (.g 4 7 8)) (.s 5 12) (.g 7
  17 4))) (.g 8 8 8))) (.g 12 12 4)) (.s 1 5) (.g 4 4 6))) (.n 42 (.s 2 40) (.n 41 (.n 43 (.s 2
  41) (.s 1 42) (.n 80 (.s 40 40) (.n 79 (.n 38 (.s 2 38) (.s 38 42) (.n 82 (.s 41 41) (.n 83 (.n
  81 (.s 2 79) (.s 1 80) (.n 22 (.n 11 (.s 11 11) (.n 63 (.s 22 41) (.n 9 (.n 74 (.s 9 74) (.s 11
  63) (.g 4 38 4)) (.s 9 11) (.g 4 5 9)) (.g 4 19 5)) (.g 11 38 4)) (.s 20 22) (.g 19 22 5))) (.s
  1 82) (.g 5 38 5)) (.g 4 38 5))) (.s 1 79) (.g 4 43 4)) (.g 5 43 4))) (.s 1 41) (.g 4 5 4)) (.g
  5 5 4))

def tree10_86_15 : Tree :=
  .n 32 (.n 72 (.s 32 40) (.n 8 (.s 8 32) (.s 8 72) (.n 9 (.s 9 32) (.n 30 (.s 2 30) (.s 30 42)
  (.n 73 (.s 32 41) (.s 1 72) (.n 21 (.n 33 (.n 11 (.s 11 21) (.n 19 (.s 2 19) (.n 7 (.s 7 33) (.n
  6 (.n 3 (.s 3 3) (.n 45 (.n 13 (.s 13 32) (.n 29 (.n 31 (.s 2 29) (.s 11 31) (.n 14 (.n 18 (.s
  14 18) (.s 1 18) (.g 18 31 4)) (.s 1 13) (.g 14 31 4))) (.s 13 29) (.g 20 29 4)) (.g 4 13 8))
  (.s 3 42) (.g 4 45 4)) (.g 3 3 3)) (.s 1 6) (.g 6 43 4)) (.g 4 7 4)) (.g 19 30 4)) (.g 11 30 4))
  (.s 9 33) (.g 8 33 4)) (.s 21 21) (.g 20 21 4)))) (.g 4 9 8))) (.g 20 20 4)) (.n 74 (.n 33 (.s
  33 41) (.s 1 32) (.n 5 (.s 5 74) (.n 6 (.n 85 (.s 6 79) (.s 5 80) (.g 20 33 4)) (.s 1 5) (.g 6
  43 4)) (.g 4 33 5))) (.s 32 42) (.g 4 38 4)) (.n 84 (.n 5 (.s 5 79) (.n 6 (.n 3 (.s 3 3) (.n 45
  (.n 47 (.s 2 45) (.s 5 42) (.n 83 (.n 85 (.s 2 83) (.s 5 80) (.n 21 (.n 15 (.s 6 15) (.n 8 (.s 2
  6) (.s 3 5) (.n 37 (.n 44 (.s 40 44) (.n 39 (.s 2 37) (.s 3 39) (.n 14 (.n 16 (.s 2 14) (.s 1
  15) (.n 86 (.s 2 84) (.s 42 44) (.g 16 38 4))) (.s 1 14) (.g 14 39 4))) (.g 4 8 4)) (.s 5 37)
  (.g 8 37 4))) (.g 15 38 4)) (.s 21 21) (.g 21 32 4))) (.s 3 80) (.g 4 47 4))) (.s 3 42) (.g 4 45
  4)) (.g 4 4 3)) (.s 1 5) (.g 6 43 4)) (.g 5 32 5)) (.s 42 42) (.g 20 32 4))

def tree10_86_16 : Tree :=
  .n 77 (.n 79 (.s 2 77) (.s 1 79) (.n 43 (.n 3 (.s 3 40) (.n 41 (.s 2 41) (.s 1 41) (.n 6 (.n 45
  (.s 2 43) (.s 3 42) (.n 81 (.n 83 (.s 2 81) (.s 3 80) (.n 5 (.n 7 (.s 2 5) (.n 10 (.s 5 5) (.s 3
  7) (.g 10 41 4)) (.g 7 20 7)) (.n 10 (.n 47 (.n 7 (.s 7 40) (.n 8 (.s 2 6) (.s 1 7) (.n 39 (.n
  78 (.s 39 39) (.n 37 (.s 2 37) (.s 5 37) (.n 73 (.n 75 (.s 2 73) (.s 3 75) (.n 35 (.n 74 (.s 35
  39) (.n 12 (.s 2 10) (.s 5 7) (.n 84 (.n 11 (.s 11 73) (.n 44 (.s 40 44) (.n 31 (.n 21 (.s 10
  21) (.s 21 21) (.n 30 (.s 10 30) (.s 30 44) (.g 21 30 4))) (.s 11 31) (.g 12 31 4)) (.g 4 8 4))
  (.g 4 11 8)) (.s 42 42) (.g 8 12 8))) (.g 4 38 4)) (.s 7 35) (.g 8 35 4))) (.s 5 73) (.g 4 37
  4))) (.g 8 38 4)) (.s 3 39) (.g 8 39 4))) (.g 7 20 7)) (.s 5 42) (.g 4 47 4)) (.s 5 5) (.g 10 41
  4)) (.g 4 5 4))) (.s 1 80) (.g 4 45 4))) (.s 3 3) (.g 6 41 4))) (.g 3 3 4)) (.s 1 42) (.g 4 43
  4))) (.n 3 (.n 43 (.s 3 40) (.s 1 42) (.n 79 (.n 76 (.s 3 76) (.s 1 76) (.n 6 (.s 3 3) (.n 74
  (.n 72 (.s 2 72) (.n 8 (.n 81 (.s 2 79) (.s 1 80) (.n 11 (.s 3 8) (.n 22 (.n 24 (.s 2 22) (.n 5
  (.s 2 3) (.s 1 5) (.n 18 (.s 18 22) (.s 6 18) (.g 18 18 5))) (.g 20 24 4)) (.s 11 11) (.g 22 22
  4)) (.g 11 38 4))) (.s 8 72) (.g 4 8 8)) (.g 20 20 4)) (.s 6 74) (.g 4 38 4)) (.g 6 38 4))) (.s
  1 79) (.g 4 43 4))) (.s 3 77) (.g 3 3 4)) (.n 41 (.n 43 (.s 2 41) (.s 1 42) (.n 79 (.n 81 (.s 2
  79) (.s 1 80) tree10_86_15) (.s 1 79) (.g 4 43 4))) (.s 1 41) (.g 4 41 4))

def tree10_86_17 : Tree :=
  .n 39 (.n 41 (.s 2 39) (.s 3 41) (.n 77 (.n 81 (.n 79 (.s 2 77) (.s 1 78) (.n 43 (.n 7 (.s 7 77)
  (.n 75 (.s 2 75) (.s 3 75) (.n 83 (.s 2 81) (.s 1 82) (.n 10 (.n 47 (.n 5 (.s 5 5) (.n 74 (.s 10
  74) (.n 37 (.s 2 37) (.s 7 37) (.n 14 (.n 73 (.n 70 (.s 14 70) (.n 11 (.s 11 73) (.n 35 (.n 71
  (.s 2 71) (.s 1 70) (.n 12 (.s 2 10) (.s 1 11) (.n 49 (.s 2 47) (.s 5 44) (.n 30 (.s 10 30) (.s
  30 44) (.n 21 (.s 14 21) (.n 23 (.n 13 (.s 10 13) (.n 17 (.s 6 17) (.n 66 (.s 23 43) (.n 31 (.n
  27 (.n 16 (.s 2 14) (.s 1 16) (.n 26 (.s 14 26) (.s 5 21) (.n 62 (.s 23 39) (.n 63 (.s 10 63)
  (.s 1 62) (.n 33 (.s 2 31) (.s 11 33) (.n 18 (.n 69 (.n 15 (.s 15 69) (.n 65 (.s 18 47) (.s 1
  65) (.n 29 (.s 2 27) (.s 15 29) (.g 4 29 4))) (.g 15 16 4)) (.s 1 69) (.g 4 33 4)) (.s 1 17) (.g
  18 33 4)))) (.g 4 26 4)))) (.s 17 27) (.g 12 27 4)) (.s 13 31) (.g 8 31 4)) (.g 4 30 4)) (.g 17
  30 4)) (.g 4 13 4)) (.s 21 23) (.g 20 23 4)) (.g 21 30 4)))))) (.s 35 35) (.g 8 35 4)) (.g 4 11
  8)) (.g 4 34 4)) (.s 1 73) (.g 4 37 4)) (.s 7 7) (.g 14 37 4))) (.g 4 38 4)) (.g 4 5 4)) (.s 3
  44) (.g 4 47 4)) (.s 3 7) (.g 10 41 4)))) (.g 7 8 8)) (.s 1 43) (.g 4 43 4))) (.s 1 80) (.g 8 41
  4)) (.s 1 77) (.g 4 41 4))) (.s 39 39) (.n 75 (.n 79 (.n 5 (.s 5 79) (.n 77 (.s 2 75) (.s 1 77)
  (.n 9 (.s 9 75) (.n 81 (.s 2 79) (.s 1 80) (.n 10 (.n 45 (.n 74 (.s 10 74) (.n 37 (.n 85 (.s 6
  79) (.s 1 85) (.n 14 (.n 70 (.s 14 70) (.n 73 (.s 2 73) (.s 1 73) (.n 47 (.s 2 45) (.s 3 44) (.n
  12 (.s 2 10) (.s 3 9) (.n 35 (.s 2 35) (.s 9 35) (.n 18 (.n 71 (.n 19 (.s 18 19) (.n 13 (.s 13
  71) (.n 25 (.n 11 (.s 11 14) (.n 15 (.s 10 15) (.n 29 (.n 30 (.s 10 30) (.s 11 19) (.n 23 (.s 2
  23) (.n 22 (.s 18 22) (.s 1 22) (.n 31 (.s 2 29) (.s 13 31) (.g 22 31 4))) (.g 23 30 4))) (.s 15
  29) (.g 12 29 4)) (.g 15 34 4)) (.g 4 11 4)) (.s 19 25) (.g 20 25 4)) (.g 4 13 8)) (.g 19 34 4))
  (.s 1 70) (.g 4 35 4)) (.s 9 9) (.g 18 35 4)))))) (.g 4 34 4)) (.s 5 9) (.g 14 39 4))) (.s 37
  37) (.g 8 37 4)) (.g 4 38 4)) (.s 1 44) (.g 4 45 4)) (.s 1 9) (.g 10 39 4))) (.g 4 9 8))) (.g 5
  5 4)) (.s 1 78) (.g 8 39 4)) (.s 3 75) (.g 4 39 4))

def tree10_86_18 : Tree :=
  .n 37 (.n 22 (.n 11 (.s 11 11) (.n 15 (.s 15 22) (.n 44 (.s 22 22) (.n 33 (.n 45 (.n 5 (.s 5 40)
  (.n 49 (.n 9 (.s 9 40) (.n 18 (.s 18 22) (.s 3 15) (.n 35 (.s 2 33) (.s 9 35) (.g 18 35 4))) (.g
  4 9 8)) (.s 5 44) (.g 4 49 4)) (.g 5 5 4)) (.s 1 44) (.g 4 45 4)) (.s 11 33) (.g 12 33 4)) (.g 4
  8 4)) (.g 15 38 4)) (.g 11 38 4)) (.n 11 (.n 5 (.s 5 6) (.n 17 (.s 6 11) (.s 5 17) (.g 4 17 8))
  (.g 5 5 4)) (.s 11 11) (.g 11 38 4)) (.n 31 (.s 6 31) (.n 62 (.n 25 (.s 25 37) (.n 56 (.s 6 56)
  (.s 25 31) (.g 4 20 4)) (.g 20 25 4)) (.s 31 31) (.g 8 22 4)) (.g 22 31 4))) (.n 74 (.n 9 (.s 9
  74) (.n 72 (.s 2 72) (.n 76 (.s 2 74) (.n 34 (.s 6 34) (.s 3 34) (.n 43 (.s 40 43) (.s 37 43)
  (.n 10 (.n 79 (.n 5 (.s 5 5) (.n 64 (.s 10 64) (.n 39 (.s 39 40) (.s 37 39) (.n 14 (.n 75 (.n 7
  (.s 7 7) (.n 16 (.s 2 14) (.s 7 9) (.n 65 (.s 10 65) (.s 1 64) (.n 35 (.s 35 40) (.s 35 37) (.n
  18 (.n 71 (.n 56 (.s 18 56) (.n 19 (.n 29 (.s 10 19) (.n 52 (.s 19 52) (.n 30 (.s 10 30) (.s 1
  29) (.n 23 (.n 66 (.n 41 (.s 18 23) (.n 48 (.s 18 48) (.s 7 41) (.g 4 12 4)) (.g 4 41 4)) (.s 29
  37) (.g 4 30 4)) (.s 23 29) (.g 23 30 4))) (.g 4 16 4)) (.g 4 29 4)) (.s 19 37) (.g 19 34 4))
  (.g 4 20 4)) (.s 1 71) (.g 4 35 4)) (.s 9 9) (.g 18 35 4))))) (.g 4 7 4)) (.s 1 75) (.g 4 39 4))
  (.s 5 9) (.g 14 39 4))) (.g 12 20 4)) (.g 5 5 4)) (.s 1 79) (.g 4 43 4)) (.s 1 9) (.g 10 43
  4)))) (.g 4 8 8)) (.g 20 20 4)) (.g 4 9 8)) (.s 37 37) (.g 4 38 4)) (.g 8 37 4)

def tree10_86_19 : Tree :=
  .n 70 (.n 11 (.s 11 70) (.n 15 (.s 15 70) (.n 35 (.s 35 35) (.n 72 (.s 2 70) (.n 76 (.s 6 70)
  (.n 10 (.n 5 (.s 5 5) (.n 60 (.s 10 60) (.n 30 (.s 10 30) (.s 5 30) (.n 45 (.s 40 45) (.s 15 45)
  (.n 71 (.s 6 71) (.s 1 71) (.n 75 (.s 2 75) (.s 1 75) (.n 37 (.s 37 40) (.s 35 37) (.n 14 (.n 73
  (.n 56 (.s 14 56) (.n 21 (.n 19 (.s 2 19) (.n 27 (.s 6 21) (.n 52 (.s 21 52) (.n 26 (.s 14 26)
  (.s 1 26) (.n 25 (.n 62 (.n 39 (.s 14 25) (.n 48 (.s 14 48) (.n 44 (.n 9 (.n 54 (.s 10 44) (.s
  15 39) (.n 18 (.s 9 9) (.s 1 18) (.g 4 18 4))) (.s 9 39) (.g 4 9 4)) (.s 5 39) (.g 4 8 4)) (.g 4
  12 4)) (.g 4 39 4)) (.s 27 35) (.g 4 26 4)) (.s 25 27) (.g 25 26 4))) (.g 8 12 4)) (.g 12 27 4))
  (.g 19 20 4)) (.s 21 35) (.g 21 30 4)) (.g 4 20 4)) (.s 1 72) (.g 4 37 4)) (.s 1 14) (.g 14 37
  4))))))) (.g 8 20 4)) (.g 4 5 4)) (.s 1 10) (.g 10 41 4)) (.g 4 8 8)) (.g 20 20 4)) (.g 12 35
  4)) (.g 4 15 8)) (.g 4 11 8)) (.n 10 (.n 35 (.n 5 (.s 5 5) (.n 71 (.s 6 71) (.s 1 70) (.n 67 (.s
  10 67) (.s 3 67) (.n 22 (.n 11 (.s 11 11) (.n 13 (.s 13 22) (.n 44 (.s 22 22) (.n 31 (.n 18 (.s
  18 22) (.s 5 13) (.n 33 (.s 2 31) (.s 11 33) (.g 18 33 4))) (.s 13 31) (.g 4 31 4)) (.g 4 8 4))
  (.g 13 38 4)) (.g 4 11 8)) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s 2 11) (.s 9 13) (.g 13 38 4)) (.g 9
  38 4)) (.s 11 11) (.g 4 11 8)) (.n 29 (.s 6 29) (.n 58 (.n 19 (.s 19 58) (.n 48 (.s 10 48) (.s
  19 29) (.g 4 12 4)) (.g 19 20 4)) (.s 29 29) (.g 4 22 4)) (.g 22 29 4))))) (.g 4 5 4)) (.s 35
  35) (.g 12 35 4)) (.s 10 70) (.g 10 41 4)) (.n 34 (.s 6 34) (.n 31 (.n 9 (.s 9 31) (.n 10 (.n 18
  (.n 43 (.n 30 (.s 10 30) (.n 13 (.s 13 18) (.n 74 (.s 31 43) (.n 26 (.n 44 (.s 18 26) (.s 30 44)
  (.g 4 8 4)) (.s 13 13) (.g 12 26 4)) (.g 4 38 4)) (.g 13 38 4)) (.g 8 30 4)) (.s 9 34) (.g 4 43
  4)) (.s 9 9) (.g 18 20 4)) (.s 1 9) (.g 10 41 4)) (.g 9 38 4)) (.s 3 31) (.g 20 31 4)) (.g 4 34
  4))

def tree10_86_20 : Tree :=
  .n 38 (.s 2 38) (.n 76 (.n 78 (.s 2 76) (.n 82 (.s 6 76) (.n 44 (.n 46 (.s 2 44) (.s 38 46) (.n
  31 (.n 37 (.s 6 31) (.s 1 37) (.n 77 (.n 75 (.s 2 75) (.s 3 75) (.n 35 (.n 5 (.s 5 35) (.n 79
  (.s 2 77) (.s 1 78) (.n 83 (.s 6 77) (.s 1 82) (.n 9 (.s 9 31) (.n 14 (.n 47 (.n 7 (.s 7 7) (.n
  33 (.s 2 31) (.s 5 33) (.n 18 (.n 29 (.s 2 29) (.s 9 29) (.n 22 (.s 18 22) (.n 65 (.s 18 47) (.n
  11 (.n 56 (.n 13 (.s 2 11) (.s 9 13) (.n 58 (.s 2 56) (.s 7 58) (.g 13 13 4))) (.s 9 56) (.g 4
  20 4)) (.s 11 11) (.g 4 11 8)) (.g 4 29 4)) (.g 22 29 4))) (.s 9 9) (.g 18 33 4))) (.g 7 7 4))
  (.s 9 38) (.g 4 47 4)) (.s 5 9) (.g 14 37 4)) (.g 9 42 4)))) (.g 5 5 4)) (.s 3 35) (.g 8 35 4)))
  (.s 1 77) (.g 8 37 4))) (.n 7 (.n 37 (.s 7 37) (.s 1 37) (.n 77 (.n 47 (.s 7 40) (.s 31 47) (.n
  83 (.s 6 77) (.s 1 82) (.g 4 47 4))) (.s 1 77) (.g 8 37 4))) (.s 7 31) (.g 7 7 4)) (.n 83 (.n 7
  (.s 7 76) (.n 10 (.n 5 (.s 5 5) (.n 85 (.s 2 83) (.s 1 84) (.n 33 (.n 11 (.s 11 33) (.n 22 (.s
  22 22) (.s 11 11) (.g 22 31 4)) (.g 11 42 4)) (.s 5 33) (.g 20 33 4))) (.g 5 5 4)) (.s 3 7) (.g
  4 10 4)) (.g 7 7 4)) (.s 1 82) (.g 20 31 4)))) (.s 38 44) (.g 4 8 4)) (.g 8 42 4)) (.g 4 42 4))
  (.s 38 38) (.g 4 8 8)) (.n 12 (.s 6 6) (.n 72 (.n 74 (.s 2 72) (.n 78 (.s 6 72) (.n 66 (.s 6 66)
  (.s 12 66) (.n 5 (.n 10 (.s 5 5) (.s 10 74) (.n 24 (.n 26 (.s 2 24) (.n 48 (.s 24 24) (.s 26 48)
  (.g 8 8 4)) (.g 8 26 4)) (.s 12 12) (.g 10 24 4))) (.n 17 (.n 11 (.s 6 11) (.s 1 11) (.n 79 (.n
  81 (.s 2 79) (.s 1 80) (.g 11 38 4)) (.s 1 78) (.g 4 11 8))) (.s 5 12) (.g 17 17 4)) (.g 5 5
  4))) (.g 4 42 4)) (.g 4 38 4)) (.s 12 72) (.g 20 20 4)) (.n 83 (.n 77 (.s 6 77) (.s 3 77) (.n 81
  (.s 2 81) (.s 1 80) (.n 85 (.s 2 83) (.s 1 84) tree10_86_18))) (.s 1 83) (.n 41 (.n 39 (.s 2 39)
  (.n 43 (.s 2 41) (.n 82 (.s 41 41) (.s 39 43) (.g 8 42 4)) (.g 8 43 4)) (.g 12 39 4)) (.n 39 (.n
  43 (.n 82 (.s 39 43) (.s 41 41) (.g 8 42 4)) (.s 41 43) (.g 8 43 4)) (.s 39 41) (.g 12 39 4))
  (.n 77 (.n 81 (.n 85 (.n 79 (.s 2 77) (.s 1 79) tree10_86_19) (.s 1 84) (.g 12 41 4)) (.s 1 80)
  (.g 8 41 4)) (.s 3 77) (.g 4 41 4)))))

def tree10_86_21 : Tree :=
  .n 80 (.s 40 40) (.n 42 (.s 2 40) (.n 38 (.s 2 38) (.s 38 42) tree10_86_16) (.n 6 (.n 8 (.s 2 6)
  (.n 72 (.n 78 (.s 6 72) (.n 70 (.s 2 70) (.s 8 70) (.n 7 (.n 3 (.s 3 3) (.n 5 (.s 2 5) (.s 3 5)
  (.g 5 5 4)) (.g 4 42 3)) (.s 1 7) (.g 7 7 7))) (.g 4 42 4)) (.s 8 72) (.g 20 20 4)) (.n 3 (.s 3
  3) (.n 84 (.n 44 (.s 40 44) (.n 78 (.s 6 78) (.n 82 (.s 2 82) (.n 34 (.s 6 34) (.s 34 44) (.n 86
  (.s 2 84) (.n 38 (.s 2 38) (.s 38 44) tree10_86_17) (.g 20 34 4))) (.g 8 42 4)) (.g 4 42 4)) (.g
  4 8 4)) tree10_86_20 (.n 12 (.s 6 6) (.n 9 (.n 7 (.s 2 7) (.n 5 (.n 10 (.s 5 5) (.s 3 7) (.g 10
  42 4)) (.s 5 7) (.g 5 5 4)) (.g 8 20 7)) (.s 3 9) (.g 4 8 9)) (.g 8 12 8))) (.n 38 (.s 2 38) (.n
  76 (.n 36 (.s 36 40) (.n 74 (.s 2 74) (.s 36 38) (.g 8 42 3)) (.g 4 8 3)) (.s 38 38) (.g 4 8 8))
  (.g 3 3 4)))) (.n 5 (.n 3 (.s 2 3) (.s 3 3) (.n 7 (.s 2 5) (.s 1 6) (.g 3 7 4))) (.s 1 5) (.g 5
  5 4)) (.g 4 6 4))) (.n 7 (.n 5 (.s 2 5) (.n 9 (.s 2 7) (.n 8 (.n 14 (.s 7 7) (.s 5 9) (.n 6 (.s
  2 6) (.s 1 5) (.n 18 (.n 16 (.s 2 16) (.n 42 (.s 2 40) (.n 26 (.s 8 18) (.s 16 26) (.g 6 26 6))
  (.g 4 6 4)) (.g 16 16 6)) (.s 9 9) (.g 14 18 6)))) (.s 1 8) (.g 8 8 8)) (.g 4 4 9)) (.g 20 20
  5)) (.n 8 (.n 6 (.s 2 6) (.s 1 6) (.n 16 (.s 8 8) (.n 42 (.s 2 40) (.n 26 (.n 58 (.n 28 (.s 2
  26) (.n 56 (.s 2 56) (.s 28 28) (.g 4 20 4)) (.g 20 28 4)) (.s 16 42) (.g 6 20 4)) (.s 16 26)
  (.g 6 26 6)) (.g 4 6 4)) (.g 16 16 6))) (.s 1 7) (.g 8 8 8)) (.g 4 20 7))

def tree10_86_22 : Tree :=
  .n 32 (.n 16 (.s 16 16) (.n 34 (.s 2 32) (.n 8 (.s 8 32) (.s 8 8) (.n 20 (.s 20 20) (.n 72 (.s
  32 40) (.n 10 (.n 38 (.s 2 38) (.s 34 38) (.n 50 (.s 10 40) (.s 16 34) (.g 4 38 1))) (.s 10 10)
  (.g 1 1 1)) (.g 4 4 8)) (.g 4 8 1))) (.g 1 1 4)) (.g 4 4 1)) (.n 16 (.n 5 (.n 10 (.s 5 5) (.n 20
  (.s 20 20) (.s 10 10) (.n 8 (.s 8 8) (.n 56 (.s 16 40) (.n 48 (.n 42 (.s 2 40) (.s 10 32) (.n 14
  (.s 2 14) (.n 6 (.n 54 (.s 6 48) (.n 18 (.s 2 16) (.s 8 10) (.n 46 (.s 2 46) (.s 8 46) (.g 18 20
  1))) (.g 4 42 1)) (.s 6 8) (.g 6 6 1)) (.g 14 20 1))) (.s 8 48) (.g 20 20 1)) (.g 4 20 4)) (.g 4
  8 1))) (.g 1 1 1)) (.n 10 (.n 37 (.n 27 (.s 10 27) (.s 5 27) (.n 18 (.s 2 16) (.n 39 (.s 2 37)
  (.n 36 (.n 34 (.s 2 34) (.s 5 34) (.g 1 1 4)) (.s 18 18) (.g 1 27 1)) (.g 4 27 1)) (.g 1 18 1)))
  (.s 5 32) (.g 1 4 4)) (.s 5 5) (.g 1 1 1)) (.n 14 (.s 2 14) (.n 18 (.s 2 16) (.s 14 18) (.g 5 5
  1)) (.g 1 5 1))) (.s 16 16) (.g 4 4 1)) (.n 20 (.s 20 20) (.n 10 (.n 12 (.s 2 10) (.n 8 (.s 2 8)
  (.s 8 12) (.n 24 (.n 16 (.s 16 24) (.n 34 (.s 10 24) (.n 48 (.s 24 24) (.n 17 (.n 23 (.s 17 23)
  (.n 3 (.n 64 (.s 24 40) (.s 16 48) (.n 6 (.s 3 3) (.s 6 6) (.g 8 8 6))) (.s 3 20) (.g 4 4 3))
  (.g 1 23 1)) (.s 17 17) (.g 1 8 1)) (.g 8 32 1)) (.g 1 1 4)) (.g 4 4 1)) (.s 12 12) (.g 8 8 1)))
  (.g 12 12 1)) (.s 10 10) (.g 1 1 1)) (.g 4 20 1))

def tree10_86_23 : Tree :=
  .n 38 (.s 38 39) (.s 38 40) (.n 79 (.s 2 77) (.s 1 78) (.n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.n
  6 (.n 9 (.n 75 (.s 2 75) (.s 3 75) (.n 7 (.s 2 5) (.s 3 7) (.n 12 (.s 6 6) (.n 15 (.s 6 9) (.s 3
  12) (.g 4 15 7)) (.g 7 12 7)))) (.s 1 9) (.g 9 38 4)) (.s 3 3) (.g 6 41 4)) (.g 10 37 4)) (.g 3
  3 4)) (.n 6 (.n 10 (.n 73 (.n 3 (.s 3 3) (.n 43 (.n 45 (.s 2 43) (.s 5 40) (.n 81 (.n 83 (.s 2
  81) (.s 5 78) (.n 20 (.s 10 10) (.s 20 20) (.n 8 (.s 2 6) (.s 3 5) (.n 80 (.n 7 (.s 7 73) (.n 74
  (.s 6 74) (.n 47 (.n 75 (.s 2 73) (.s 1 74) (.n 35 (.n 12 (.s 2 10) (.s 5 7) (.n 33 (.s 2 33)
  (.s 7 33) (.n 69 (.n 11 (.s 11 69) (.n 18 (.n 9 (.s 9 9) (.n 31 (.n 13 (.s 13 18) (.n 27 (.n 34
  (.s 34 35) (.s 34 40) (.n 17 (.s 10 17) (.n 22 (.s 22 47) (.s 5 17) (.n 29 (.s 2 27) (.s 11 29)
  (.g 22 29 4))) (.g 17 34 4))) (.s 13 27) (.g 20 27 4)) (.g 13 38 4)) (.s 9 31) (.g 12 31 4)) (.g
  4 9 4)) (.s 7 11) (.g 18 33 4)) (.g 4 11 8)) (.s 5 69) (.g 4 33 4)))) (.s 5 35) (.g 8 35 4)))
  (.s 7 40) (.g 4 47 4)) (.g 4 38 4)) (.g 7 20 7)) (.s 40 40) (.g 8 8 8))))) (.s 3 78) (.g 4 45
  4))) (.s 3 40) (.g 4 43 4)) (.g 3 3 4)) (.s 5 73) (.g 4 37 4)) (.s 5 5) (.g 10 37 4)) (.s 1 5)
  (.g 6 41 4)) (.g 4 5 4)))

def tree10_86_24 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 20 (.s 10 10) (.s 20 20) (.n 13 (.n 23 (.s 10 13) (.n 26 (.s 13 13) (.n
  3 (.s 3 10) (.s 3 23) (.n 14 (.n 27 (.s 13 14) (.s 1 26) (.g 27 27 3)) (.s 14 26) (.g 3 14 3)))
  (.g 20 26 4)) (.g 23 23 4)) (.n 26 (.n 8 (.s 2 8) (.s 5 8) (.n 6 (.n 12 (.s 2 10) (.s 1 12) (.n
  52 (.s 26 26) (.n 45 (.s 6 39) (.s 5 40) (.n 65 (.s 26 39) (.s 13 52) (.n 29 (.s 10 29) (.n 42
  (.n 81 (.s 39 42) (.s 29 52) (.g 4 45 4)) (.s 13 29) (.g 4 42 4)) (.g 4 29 4)))) (.g 8 12 4)))
  (.s 1 5) (.g 6 8 8))) (.s 13 13) (.g 20 26 4)) (.n 49 (.s 10 39) (.n 9 (.n 48 (.s 9 39) (.s 1
  48) (.n 8 (.s 2 8) (.n 3 (.n 42 (.s 3 39) (.n 82 (.n 84 (.s 2 82) (.s 42 42) (.g 4 48 4)) (.s 40
  42) (.g 13 37 4)) (.g 4 42 4)) (.s 3 5) (.g 4 13 3)) (.g 8 8 4))) (.s 9 40) (.g 9 37 4)) (.g 4
  13 4)))) (.g 4 5 4)) (.n 5 (.n 9 (.n 11 (.s 2 9) (.s 1 10) (.n 7 (.s 2 5) (.n 47 (.n 42 (.s 5
  42) (.n 35 (.n 30 (.s 5 30) (.s 10 30) (.n 3 (.s 2 3) (.s 3 7) (.g 3 3 3))) (.s 7 35) (.g 11 35
  4)) (.g 4 42 4)) (.s 7 40) (.g 4 11 4)) (.g 11 11 7))) (.s 1 9) (.g 9 37 4)) (.s 5 5) (.g 4 5
  4)) (.n 6 (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.n 5 (.n 9 (.n 7 (.s 2 5) (.s 1 7) (.n 11 (.s 2 9) (.s
  3 8) (.g 11 11 7))) (.s 1 8) (.g 9 37 4)) (.s 3 5) (.g 4 5 4)) (.g 4 10 8)) (.g 3 10 3)) (.n 3
  (.n 5 (.s 2 3) (.s 1 5) (.g 4 5 4)) (.s 3 3) (.g 3 10 3)) (.n 20 (.n 9 (.n 48 (.s 9 39) (.n 8
  (.n 24 (.n 15 (.s 9 15) (.n 26 (.s 2 24) (.n 52 (.n 60 (.s 8 52) (.n 75 (.n 23 (.s 23 52) (.n 83
  (.s 8 75) (.s 23 60) (.g 10 41 4)) (.g 23 23 4)) (.s 15 60) (.g 6 37 4)) (.g 6 6 6)) (.s 26 26)
  (.g 10 10 4)) (.g 4 26 6)) (.g 15 15 6)) (.s 24 24) (.g 6 24 6)) (.s 8 40) (.g 4 10 8)) (.g 6 10
  4)) (.n 8 (.n 18 (.s 2 18) (.s 9 9) (.n 12 (.s 8 12) (.n 28 (.s 8 20) (.s 12 28) (.g 18 28 4))
  (.g 12 18 6))) (.s 1 8) (.g 4 10 8)) (.g 9 37 4)) (.s 20 20) (.g 10 20 6)))

def tree10_86_25 : Tree :=
  .n 60 (.n 80 (.s 20 60) (.s 40 40) (.n 30 (.s 30 30) (.n 6 (.n 8 (.s 2 6) (.n 54 (.s 6 54) (.n
  46 (.n 44 (.s 2 44) (.n 52 (.s 6 46) (.s 8 44) (.g 10 10 4)) (.g 4 44 4)) (.s 8 46) (.g 4 10 4))
  (.g 4 18 4)) (.g 8 8 8)) (.n 3 (.n 46 (.n 44 (.s 2 44) (.n 38 (.n 8 (.s 8 38) (.n 5 (.s 2 3) (.s
  1 5) (.n 22 (.s 2 20) (.s 8 22) (.g 18 22 5))) (.g 8 8 8)) (.s 6 38) (.g 10 38 4)) (.g 4 44 4))
  (.s 6 40) (.g 4 10 4)) (.s 3 3) (.g 3 4 4)) (.n 22 (.s 2 20) (.n 62 (.s 2 60) (.s 22 40) (.g 4
  10 6)) (.g 10 22 6))) (.g 18 30 4))) (.n 8 (.n 76 (.n 68 (.s 8 68) (.n 28 (.s 8 20) (.s 28 40)
  (.n 78 (.s 2 76) (.n 38 (.s 38 38) (.s 38 40) (.n 74 (.s 2 74) (.n 75 (.n 6 (.s 2 6) (.s 6 68)
  (.n 77 (.s 2 75) (.s 1 77) (.g 6 39 4))) (.s 1 74) (.g 4 39 4)) (.g 4 38 4))) (.g 18 28 4))) (.g
  18 18 4)) (.n 75 (.n 77 (.s 2 75) (.s 1 76) (.n 6 (.s 2 6) (.n 46 (.n 54 (.s 8 46) (.s 6 54) (.g
  4 18 4)) (.s 6 40) (.g 4 10 4)) (.g 6 39 4))) (.s 1 75) (.g 4 39 4)) (.n 6 (.s 2 6) (.n 3 (.n 5
  (.s 2 3) (.s 1 5) (.g 5 39 4)) (.s 3 3) (.g 3 4 4)) (.g 10 18 6))) (.n 52 (.n 54 (.s 2 52) (.n
  46 (.n 48 (.s 2 46) (.s 8 40) (.n 6 (.s 6 46) (.s 6 54) (.g 6 10 4))) (.s 8 46) (.g 4 10 4)) (.g
  4 18 4)) (.s 8 52) (.g 10 10 4)) (.n 80 (.n 78 (.s 2 78) (.n 82 (.s 2 80) (.n 79 (.n 81 (.s 2
  79) (.s 1 81) (.g 10 39 4)) (.s 1 78) (.g 8 39 4)) (.g 8 10 8)) (.g 4 10 8)) (.s 40 40) (.g 8 8
  8))) (.g 10 18 4)

def tree10_86_26 : Tree :=
  .n 18 (.s 2 18) (.n 22 (.s 2 20) (.s 18 22) (.n 58 (.n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 52
  (.s 6 52) (.s 12 40) (.n 10 (.s 10 10) (.n 8 (.s 2 6) (.s 8 10) (.n 5 (.n 80 (.n 75 (.s 5 75)
  (.n 76 (.n 7 (.s 2 5) (.s 3 7) (.n 78 (.s 2 76) (.s 3 75) (.g 7 39 4))) (.s 1 75) (.g 22 22 4))
  (.g 4 39 4)) (.s 40 40) (.g 8 8 8)) (.s 5 5) (.g 4 8 5))) (.g 10 10 4))) (.n 56 (.s 2 56) (.n 38
  (.s 20 38) (.s 18 38) (.n 74 (.n 76 (.s 2 74) (.n 75 (.n 37 (.s 37 37) (.s 3 37) (.n 73 (.s 2
  73) (.s 3 73) (.g 4 37 4))) (.s 1 75) (.g 4 39 4)) (.g 22 22 4)) (.s 18 56) (.g 4 38 4))) (.g 12
  12 4))) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3) (.s 1 5) (.n 41 (.n 17 (.s 3 17) (.s 1 17) (.n 61 (.s 3
  58) (.n 62 (.n 67 (.n 42 (.s 20 42) (.n 59 (.s 3 59) (.n 21 (.s 20 21) (.s 21 21) (.n 65 (.s 2
  65) (.s 6 59) (.g 4 21 5))) (.g 5 22 4)) (.g 5 5 4)) (.s 6 61) (.g 5 22 5)) (.s 1 61) (.g 5 17
  5)) (.g 4 17 5))) (.s 1 40) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 56 (.s 2 56) (.n 74 (.n 76 (.s
  2 74) (.n 75 (.n 77 (.s 2 75) (.s 1 76) (.g 6 39 4)) (.s 1 75) (.g 4 39 4)) (.g 22 22 4)) (.s 18
  56) (.g 4 22 6)) (.g 4 4 6))) (.s 18 40) (.g 4 22 4))) (.n 10 (.s 10 10) (.n 5 (.n 3 (.s 2 3)
  (.n 7 (.s 2 5) (.s 3 7) (.n 43 (.n 41 (.s 2 41) (.s 1 40) (.n 80 (.n 75 (.s 5 75) (.n 78 (.s 2
  78) (.s 3 75) (.g 7 39 4)) (.g 4 39 4)) (.s 40 40) (.g 7 41 4))) (.s 3 40) (.g 4 7 4))) (.g 3 4
  4)) (.s 5 5) (.n 41 (.n 50 (.n 9 (.s 9 41) (.s 1 9) (.n 80 (.n 82 (.s 2 80) (.n 42 (.n 83 (.s 41
  42) (.s 1 82) (.g 4 39 5)) (.s 40 42) (.g 5 5 4)) (.g 5 5 9)) (.s 40 40) (.g 9 39 4))) (.s 10
  40) (.g 5 5 5)) (.s 1 40) (.g 4 5 4))) tree10_86_25)

def tree10_86_27 : Tree :=
  .n 24 (.s 2 22) (.s 1 23) (.n 5 (.n 75 (.s 5 75) (.n 72 (.n 76 (.n 17 (.s 5 17) (.s 17 23) (.n
  78 (.s 2 76) (.s 3 75) (.n 26 (.n 7 (.s 2 5) (.n 21 (.s 5 21) (.n 42 (.n 28 (.s 2 26) (.s 7 21)
  (.n 14 (.n 77 (.s 5 72) (.n 56 (.s 14 42) (.s 21 56) (.g 4 20 4)) (.g 17 28 4)) (.s 7 7) (.g 14
  28 4))) (.s 21 21) (.g 4 42 4)) (.g 21 21 4)) (.g 7 39 4)) (.s 3 23) (.g 20 26 4)))) (.s 1 75)
  (.g 20 24 4)) (.s 3 72) (.g 20 20 4)) (.g 4 39 4)) (.n 8 (.s 2 6) (.s 3 5) (.n 44 (.s 22 22) (.n
  21 (.n 28 (.s 6 22) (.s 5 23) (.n 84 (.n 63 (.s 21 63) (.s 23 40) (.n 11 (.s 11 11) (.n 27 (.s 6
  21) (.n 14 (.n 34 (.n 38 (.n 48 (.s 14 34) (.n 72 (.s 34 38) (.n 12 (.s 2 12) (.s 1 11) (.n 19
  (.s 2 19) (.n 16 (.s 2 14) (.s 3 16) (.n 26 (.n 35 (.s 14 21) (.s 5 35) (.n 71 (.n 13 (.s 13 13)
  (.s 13 27) (.n 49 (.s 22 49) (.s 1 48) (.g 4 13 4))) (.s 1 71) (.g 4 35 4))) (.s 1 26) (.g 16 26
  4))) (.g 12 19 4))) (.g 20 20 4)) (.g 8 8 4)) (.s 11 27) (.g 4 38 4)) (.s 11 23) (.g 8 34 4))
  (.s 3 11) (.g 14 28 4)) (.g 4 27 4)) (.g 11 20 4))) (.s 40 44) (.g 24 28 4))) (.s 21 23) (.g 21
  21 4)) (.g 4 8 4))) (.n 8 (.s 2 6) (.n 48 (.n 42 (.s 6 42) (.n 50 (.s 2 48) (.s 8 42) (.g 5 5
  5)) (.g 5 5 4)) (.s 8 40) (.g 4 4 5)) (.g 5 5 8)))

def tree10_86_28 : Tree :=
  .n 74 (.s 6 74) (.n 75 (.n 73 (.s 2 73) (.s 1 73) (.n 37 (.n 77 (.s 2 75) (.s 3 74) (.n 41 (.n
  34 (.s 34 41) (.s 34 40) (.n 86 (.s 6 80) (.n 12 (.s 6 6) (.s 12 74) (.n 83 (.n 46 (.s 37 46)
  (.s 40 46) (.n 82 (.s 2 80) (.n 85 (.s 2 83) (.s 1 85) (.n 8 (.s 2 6) (.s 8 74) (.n 5 (.s 5 75)
  (.n 10 (.n 70 (.s 10 70) (.n 35 (.s 2 35) (.s 5 35) (.n 71 (.n 9 (.s 9 71) (.n 18 (.n 49 (.n 19
  (.s 18 19) (.n 21 (.n 11 (.s 10 11) (.n 29 (.n 30 (.s 30 41) (.s 11 19) (.n 23 (.s 2 21) (.n 31
  (.s 2 29) (.s 9 31) (.n 22 (.s 22 49) (.s 1 22) (.g 22 31 4))) (.g 23 30 4))) (.s 11 29) (.g 12
  29 4)) (.g 11 34 4)) (.s 19 21) (.g 20 21 4)) (.g 19 34 4)) (.s 9 40) (.g 4 49 4)) (.s 9 9) (.g
  18 35 4)) (.g 4 9 8)) (.s 1 70) (.g 4 35 4))) (.g 4 34 4)) (.s 5 5) (.g 4 10 4)) (.g 4 5 8))))
  (.g 4 46 4))) (.s 3 83) (.g 12 39 4))) (.g 20 34 4))) (.s 1 40) (.g 4 41 4))) (.s 3 37) (.g 4 37
  4))) (.s 1 74) (.g 4 39 4)) (.n 23 (.n 21 (.s 2 21) (.n 22 (.n 24 (.s 2 22) (.s 3 21) (.n 18 (.n
  41 (.s 18 23) (.s 1 40) (.n 5 (.s 5 18) (.n 8 (.s 2 6) (.s 3 5) (.n 44 (.s 22 22) (.n 16 (.s 2
  16) (.s 5 16) (.n 26 (.n 48 (.s 22 26) (.n 45 (.s 22 23) (.s 1 44) (.n 9 (.s 9 9) (.n 49 (.s 23
  26) (.s 1 48) (.n 13 (.s 13 13) (.n 34 (.n 68 (.s 34 34) (.n 77 (.n 75 (.s 2 75) (.n 79 (.s 2
  77) (.n 76 (.n 42 (.s 34 42) (.s 21 21) (.n 78 (.s 2 76) (.s 1 78) (.g 4 42 4))) (.s 1 75) (.g
  20 24 4)) (.g 8 39 4)) (.g 4 39 4)) (.s 9 68) (.g 4 41 4)) (.g 16 20 4)) (.s 13 21) (.g 8 34 4))
  (.g 4 13 4))) (.g 4 9 4))) (.g 8 8 4)) (.s 5 21) (.g 16 26 4))) (.g 4 8 4))) (.g 4 5 4))) (.s 3
  18) (.g 18 24 4))) (.s 1 21) (.g 20 22 4)) (.g 21 21 4)) (.n 22 tree10_86_27 (.s 1 22) (.g 20 22
  4)) (.n 78 (.s 2 78) (.n 38 (.n 19 (.s 19 19) (.n 21 (.n 59 (.s 21 38) (.s 19 40) (.g 4 23 4))
  (.s 19 21) (.g 21 21 4)) (.g 19 23 4)) (.s 38 40) (.g 4 38 4)) (.g 23 23 4)))

def tree10_86_29 : Tree :=
  .n 39 (.n 41 (.s 2 39) (.s 1 40) (.n 37 (.s 2 37) (.n 77 (.n 38 (.s 38 39) (.s 1 37) (.n 3 (.n
  74 (.s 3 74) (.s 37 37) (.g 4 38 4)) (.s 3 37) (.g 3 3 4))) (.s 37 40) (.g 4 41 4)) (.n 78 (.s
  39 39) (.n 77 tree10_86_23 (.s 1 77) (.g 4 41 4)) tree10_86_24))) (.s 1 39) (.n 20 tree10_86_26
  (.s 20 20) (.n 6 (.n 3 (.s 3 3) (.n 80 tree10_86_28 (.s 40 40) (.n 8 (.s 2 6) (.n 5 (.n 7 (.s 2
  5) (.s 1 7) (.g 4 20 7)) (.s 3 5) (.g 20 20 5)) (.g 8 8 8))) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3)
  (.s 1 5) (.n 41 (.n 80 (.n 83 (.s 3 80) (.n 84 (.n 42 (.s 42 42) (.n 48 (.n 43 (.s 2 41) (.s 1
  42) (.n 7 (.s 7 41) (.s 1 6) (.g 4 7 4))) (.s 6 42) (.g 4 4 5)) (.g 5 5 4)) (.s 1 83) (.g 5 39
  5)) (.g 4 39 5)) (.s 40 40) (.g 20 20 5)) (.s 1 40) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 74 (.n
  72 (.s 2 72) (.n 3 (.n 77 (.s 3 74) (.n 5 (.s 2 3) (.s 5 72) (.n 76 (.s 2 74) (.s 1 76) (.g 5 39
  4))) (.g 6 39 4)) (.n 75 (.n 37 (.s 37 37) (.s 3 37) (.n 73 (.s 2 73) (.s 1 72) (.g 4 37 4)))
  (.s 3 72) (.g 4 39 4)) (.g 3 4 4)) (.g 20 20 4)) (.n 75 (.n 77 (.s 2 75) (.n 3 (.n 72 (.s 3 72)
  (.n 73 (.s 2 73) (.s 1 72) (.n 5 (.s 2 3) (.s 5 72) (.g 5 20 6))) (.g 20 20 4)) (.s 3 74) (.g 3
  4 4)) (.g 6 39 4)) (.s 1 74) (.g 4 39 4)) (.g 6 20 6))))

def tree10_86_30 : Tree :=
  .n 8 (.n 10 (.s 2 8) (.n 16 (.s 8 8) (.n 6 (.s 2 6) (.s 6 10) (.n 20 (.n 56 (.n 18 (.s 2 18) (.n
  58 (.s 2 56) (.s 18 40) (.g 4 6 6)) (.g 4 6 1)) (.s 16 40) (.g 4 4 6)) (.s 10 10) (.g 6 6 1)))
  (.g 4 4 1)) (.g 1 1 1)) (.n 16 (.n 32 (.s 16 16) (.s 8 32) (.n 20 (.n 10 (.s 10 10) (.n 18 (.s 2
  16) (.s 8 10) (.n 5 (.n 30 (.n 3 (.s 2 3) (.n 6 (.n 13 (.n 37 (.n 12 (.s 6 6) (.n 50 (.s 13 37)
  (.s 10 40) (.n 24 (.s 6 24) (.s 12 12) (.g 18 24 1))) (.g 12 12 1)) (.s 3 37) (.g 1 4 4)) (.s 3
  10) (.g 1 4 1)) (.s 3 3) (.g 4 6 1)) (.g 4 4 3)) (.s 10 30) (.g 4 18 1)) (.s 5 5) (.g 5 5 1)))
  (.g 1 1 1)) (.s 20 20) (.g 4 20 1))) (.s 8 8) (.g 4 4 1)) (.n 20 (.n 80 (.n 10 (.s 10 10) (.n 3
  (.n 17 (.s 3 17) (.n 34 (.n 37 (.s 3 34) (.n 5 (.s 2 3) (.s 5 5) (.n 77 (.s 3 77) (.s 37 40) (.g
  5 8 8))) (.g 1 4 4)) (.s 17 17) (.g 1 1 4)) (.g 1 8 1)) (.n 13 (.n 37 (.n 17 (.s 17 20) (.n 24
  (.s 13 24) (.n 41 (.n 7 (.s 7 13) (.s 3 7) (.n 43 (.s 2 41) (.s 3 40) (.g 4 7 4))) (.s 17 24)
  (.g 1 8 4)) (.g 8 8 1)) (.g 1 8 1)) (.s 3 37) (.g 1 4 4)) (.s 3 10) (.g 1 4 1)) (.n 30 (.n 28
  (.s 2 28) (.n 12 (.n 14 (.s 2 12) (.s 14 14) (.g 3 3 1)) (.s 12 28) (.g 1 3 1)) (.g 1 3 3)) (.s
  10 30) (.g 3 3 3))) (.g 1 1 1)) (.s 40 40) (.g 8 8 8)) (.s 20 20) (.g 4 8 1))

def tree10_86_31 : Tree :=
  .n 58 (.n 3 (.s 1 3) (.n 5 (.s 1 4) (.s 2 3) (.n 59 (.s 1 58) (.n 51 (.n 50 (.s 1 50) (.n 52 (.s
  1 51) (.s 2 50) (.g 6 6 5)) (.g 5 5 5)) (.s 8 51) (.g 5 6 5)) (.g 5 6 6))) (.n 54 (.s 4 54) (.n
  57 (.s 1 57) (.n 62 (.s 4 58) (.s 8 54) (.n 11 (.s 1 10) (.n 19 (.n 9 (.s 1 9) (.s 2 9) (.n 39
  (.s 19 39) (.n 68 (.s 10 58) (.s 11 57) (.n 22 (.n 41 (.s 19 22) (.s 2 39) (.g 3 41 3)) (.s 11
  11) (.g 22 22 3))) (.g 6 9 3))) (.s 8 11) (.g 19 19 3)) (.g 3 11 6))) (.g 3 6 6)) (.g 3 3 6)))
  (.n 60 (.n 50 (.s 10 50) (.s 8 50) (.n 5 (.s 1 4) (.n 56 (.s 4 56) (.s 2 56) (.n 3 (.s 1 3) (.s
  2 3) (.n 13 (.n 16 (.n 29 (.s 13 16) (.s 29 29) (.g 3 29 3)) (.s 8 8) (.g 16 16 3)) (.s 5 8) (.g
  13 13 3)))) (.g 5 5 5))) (.s 2 58) (.g 6 6 6)) (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n
  17 (.s 7 10) (.n 9 (.s 1 9) (.s 8 9) (.n 25 (.n 15 (.s 10 15) (.s 2 15) (.n 19 (.n 12 (.s 7 12)
  (.s 5 12) (.n 22 (.n 14 (.s 4 10) (.n 31 (.n 30 (.s 1 30) (.n 60 (.n 85 (.s 25 60) (.n 32 (.s 1
  31) (.s 2 30) (.n 68 (.n 59 (.s 1 59) (.n 62 (.s 31 31) (.n 69 (.s 1 68) (.n 48 (.n 39 (.n 38
  (.s 1 38) (.s 8 30) (.n 47 (.s 1 47) (.s 17 30) (.n 20 (.s 1 19) (.n 65 (.n 66 (.s 1 65) (.n 33
  (.n 34 (.s 1 33) (.s 14 20) (.n 61 (.s 1 60) (.s 2 59) (.g 3 34 3))) (.s 33 33) (.g 3 6 3)) (.g
  3 15 6)) (.s 20 65) (.g 3 38 3)) (.g 3 20 3)))) (.s 30 39) (.g 3 12 3)) (.s 14 48) (.g 9 15 3))
  (.g 6 15 6)) (.g 6 32 3)) (.g 3 32 3)) (.s 17 68) (.g 12 32 3))) (.g 3 58 3)) (.s 30 30) (.g 3 9
  6)) (.g 3 3 3)) (.s 14 17) (.g 3 31 3)) (.n 41 (.s 19 22) (.n 50 (.s 25 25) (.n 33 (.n 52 (.s 19
  33) (.s 2 50) (.g 14 14 3)) (.s 8 33) (.g 3 6 3)) (.g 12 14 3)) (.g 3 14 3))) (.s 5 17) (.g 12
  22 3))) (.s 2 17) (.g 15 19 3))) (.s 8 17) (.g 9 25 3))) (.g 17 17 3)) (.s 2 5) (.g 3 7 6))) (.g
  5 5 6))

def tree10_86_32 : Tree :=
  .n 36 (.n 37 (.s 1 36) (.n 32 (.s 4 32) (.s 5 32) (.n 35 (.s 1 35) (.s 2 35) (.n 7 (.n 6 (.s 1
  6) (.s 2 6) (.n 29 (.s 7 29) (.s 8 29) (.n 80 (.n 44 (.s 36 44) (.n 81 (.s 1 80) (.s 37 44) (.n
  22 (.n 23 (.s 1 22) (.n 60 (.n 61 (.s 1 60) (.n 56 (.s 4 56) (.s 5 56) (.g 3 29 3)) (.g 3 10 6))
  (.s 23 37) (.g 6 6 6)) (.g 10 23 6)) (.s 22 22) (.g 22 35 3))) (.g 10 10 3)) (.s 40 40) (.g 3 29
  6)))) (.s 2 5) (.n 38 (.n 76 (.s 38 38) (.n 39 (.s 1 38) (.s 2 37) (.n 74 (.s 36 38) (.s 2 74)
  (.n 18 (.s 18 18) (.n 19 (.s 19 19) (.s 18 19) (.n 6 (.n 12 (.s 6 6) (.n 30 (.s 6 30) (.s 12 18)
  (.g 3 3 3)) (.g 3 12 3)) (.s 2 6) (.g 7 19 6))) (.g 18 32 3)))) (.g 10 10 7)) (.s 2 38) (.g 7 7
  3))))) (.g 3 10 3)) (.n 44 (.n 45 (.s 1 44) (.s 5 40) (.n 18 (.n 72 (.n 48 (.s 4 44) (.s 8 40)
  (.n 14 (.s 4 14) (.n 12 (.n 30 (.s 12 18) (.n 28 (.s 28 44) (.s 2 28) (.n 62 (.s 18 44) (.n 76
  (.s 4 72) (.s 14 62) (.n 26 (.s 18 26) (.s 14 26) (.g 26 26 3))) (.g 10 28 3))) (.g 3 3 3)) (.s
  2 12) (.g 12 12 3)) (.g 10 14 3))) (.s 36 36) (.g 3 45 3)) (.s 18 18) (.g 3 18 3))) (.s 8 36)
  (.g 10 10 3)) (.n 6 (.n 7 (.s 1 6) (.s 2 5) (.n 38 (.n 34 (.s 4 34) (.n 37 (.s 1 37) (.n 44 (.s
  6 38) (.n 32 (.s 6 32) (.s 2 32) (.n 42 (.s 4 38) (.s 2 40) (.n 39 (.s 1 38) (.s 2 37) (.n 12
  (.s 6 6) (.n 9 (.n 15 (.s 6 9) (.n 30 (.n 59 (.n 13 (.s 4 9) (.s 2 13) (.n 50 (.s 9 50) (.n 62
  (.n 29 (.s 1 29) (.s 5 29) (.n 56 (.s 6 56) (.s 12 44) (.g 3 29 3))) (.s 12 50) (.g 3 3 7)) (.g
  13 13 3))) (.s 15 44) (.g 3 32 3)) (.s 15 15) (.g 3 3 3)) (.g 3 15 3)) (.n 11 (.n 15 (.s 4 11)
  (.n 59 (.n 17 (.s 6 11) (.s 2 15) (.n 48 (.s 11 48) (.s 8 40) (.g 7 17 3))) (.s 15 44) (.g 3 32
  3)) (.g 3 15 3)) (.s 2 9) (.g 7 11 3)) (.g 3 9 3)) (.g 3 12 3))))) (.g 10 10 3)) (.g 3 10 3))
  (.g 3 7 3)) (.s 2 38) (.g 7 7 3))) (.s 2 6) (.g 6 6 3))

def tree10_86_33 : Tree :=
  .n 3 (.s 1 3) (.s 2 3) (.n 40 (.n 44 (.s 4 40) (.n 36 (.s 4 36) (.s 8 36) (.n 6 (.n 39 (.s 1 39)
  (.s 5 39) (.n 7 (.s 1 6) (.s 2 5) (.n 34 (.s 6 34) (.n 46 (.s 6 40) (.s 2 44) (.n 9 (.n 15 (.s 6
  9) (.n 19 (.n 30 (.n 38 (.s 19 19) (.n 11 (.s 11 19) (.n 70 (.s 30 40) (.n 76 (.n 62 (.n 77 (.s
  1 76) (.n 66 (.s 4 62) (.s 11 66) (.g 3 39 3)) (.g 7 46 3)) (.s 8 62) (.g 3 3 7)) (.s 38 38) (.g
  10 10 7)) (.g 7 39 3)) (.g 11 11 3)) (.g 7 7 3)) (.s 15 15) (.g 3 3 3)) (.s 15 19) (.g 3 19 3))
  (.g 7 15 3)) (.n 11 (.n 15 (.s 4 11) (.n 19 (.n 30 (.s 11 19) (.s 15 15) (.g 3 3 3)) (.s 15 19)
  (.g 3 19 3)) (.g 7 15 3)) (.s 2 9) (.g 11 11 3)) (.g 3 9 3))) (.g 3 7 3)))) (.s 2 6) (.g 6 6
  3))) (.g 10 10 3)) tree10_86_32 (.n 6 (.n 13 (.n 7 (.s 1 6) (.s 2 5) (.n 9 (.s 4 9) (.n 14 (.s 1
  13) (.s 5 9) (.n 17 (.s 4 13) (.s 8 9) (.n 30 (.n 34 (.s 4 30) (.n 26 (.s 4 26) (.s 8 26) (.n 60
  (.s 30 30) (.n 51 (.n 52 (.s 1 51) (.s 8 52) (.g 14 14 3)) (.s 9 51) (.g 10 17 3)) (.g 10 26
  3))) (.g 3 7 3)) (.n 38 (.n 76 (.s 38 38) (.n 67 (.n 71 (.s 4 67) (.s 5 71) (.g 7 40 3)) (.s 9
  67) (.g 3 40 3)) (.g 3 17 7)) (.s 8 30) (.g 7 7 3)) (.g 3 3 3)))) (.g 7 9 3))) (.s 5 8) (.g 3 13
  3)) (.s 2 6) (.g 6 10 3)))

def tree10_86_34 : Tree :=
  .n 6 (.n 7 (.s 1 6) (.n 14 (.n 18 (.s 4 14) (.n 15 (.s 1 14) (.s 7 8) (.n 13 (.s 1 13) (.n 20
  (.s 6 14) (.s 2 18) (.n 72 (.n 36 (.s 36 36) (.s 18 18) (.n 86 (.s 14 72) (.n 66 (.s 6 66) (.s 2
  64) (.n 11 (.n 16 (.n 21 (.n 73 (.s 1 72) (.s 13 73) (.n 28 (.s 14 14) (.n 22 (.s 1 21) (.s 22
  64) (.n 77 (.n 82 (.n 3 (.s 1 3) (.n 81 (.s 1 81) (.n 83 (.s 1 82) (.s 2 81) (.n 17 (.s 1 16)
  (.s 17 64) (.n 62 (.n 31 (.s 31 31) (.s 3 28) (.n 12 (.s 1 11) (.n 76 (.s 1 76) (.s 12 64) (.g 5
  31 5)) (.g 12 31 5))) (.s 2 62) (.g 5 17 5)))) (.g 5 36 5)) (.g 20 22 3)) (.s 18 64) (.g 20 22
  5)) (.s 13 64) (.g 15 22 5))) (.g 5 28 5))) (.s 8 13) (.g 5 21 5)) (.s 2 16) (.g 10 16 5)) (.s 2
  11) (.g 11 15 5))) (.g 10 36 5))) (.s 8 64) (.n 16 (.n 17 (.s 1 16) (.n 32 (.s 16 16) (.s 32 32)
  (.n 77 (.n 82 (.n 71 (.s 6 71) (.s 7 64) (.n 26 (.n 27 (.s 1 26) (.n 81 (.s 1 81) (.s 17 64) (.n
  9 (.n 36 (.n 23 (.s 9 14) (.n 50 (.s 14 36) (.s 23 27) (.g 5 5 5)) (.g 5 23 5)) (.s 18 18) (.g 5
  36 5)) (.s 2 7) (.g 9 32 5))) (.g 5 27 5)) (.s 8 18) (.g 5 26 5))) (.s 18 64) (.g 10 32 5)) (.s
  13 64) (.g 5 32 5))) (.g 15 17 5)) (.s 2 16) (.g 16 16 5)))) (.g 13 15 5))) (.g 10 18 5)) (.s 7
  7) (.g 14 14 5)) (.g 5 7 7)) (.s 2 6) (.g 10 10 6)

def tree10_86_35 : Tree :=
  .n 78 (.n 39 (.s 39 39) (.s 17 22) (.n 84 (.s 1 83) (.n 62 (.s 16 62) (.s 22 62) (.n 11 (.n 27
  (.s 11 16) (.n 82 (.s 1 82) (.s 2 82) (.n 13 (.s 1 13) (.n 21 (.n 37 (.s 16 21) (.n 50 (.n 74
  (.s 4 74) (.s 37 37) (.n 29 (.s 21 29) (.s 2 27) (.g 5 29 5))) (.s 13 37) (.g 5 5 5)) (.g 5 37
  5)) (.s 8 13) (.g 21 21 5)) (.n 29 (.n 58 (.s 29 29) (.n 50 (.n 66 (.s 16 50) (.s 8 58) (.g 13
  13 5)) (.s 8 50) (.g 5 5 5)) (.g 5 13 5)) (.s 2 27) (.g 13 29 5)))) (.g 5 27 5)) (.s 3 8) (.g 11
  11 5))) (.g 5 39 5))) (.n 70 (.n 75 (.n 85 (.n 56 (.s 14 56) (.s 22 56) (.n 11 (.n 27 (.s 11 16)
  (.n 66 (.s 4 66) (.s 12 66) (.n 13 (.s 1 13) (.n 76 (.s 1 75) (.s 2 76) (.n 18 (.s 1 18) (.n 31
  (.n 50 (.s 19 31) (.n 86 (.s 1 85) (.s 8 78) (.n 23 (.s 4 19) (.s 23 27) (.g 23 23 5))) (.g 5 5
  5)) (.s 13 18) (.g 5 31 5)) (.g 18 18 5))) (.g 13 13 5))) (.g 5 27 5)) (.s 3 8) (.g 5 11 5)))
  (.s 7 78) (.g 15 30 5)) (.s 3 75) (.g 5 30 5)) (.s 8 70) (.g 5 25 5)) (.n 13 (.s 1 13) (.n 23
  (.s 4 19) (.n 33 (.s 14 19) (.n 50 (.n 55 (.n 31 (.s 19 31) (.s 2 31) (.n 34 (.s 16 34) (.s 12
  22) (.n 79 (.s 4 79) (.n 76 (.n 60 (.s 16 60) (.n 27 (.n 56 (.s 1 55) (.s 23 33) (.n 11 (.s 11
  16) (.s 2 11) (.g 5 11 5))) (.s 27 33) (.g 5 27 5)) (.g 5 15 5)) (.s 3 76) (.g 5 31 5)) (.g 5 34
  5)))) (.s 22 33) (.g 5 10 5)) (.s 17 33) (.g 5 5 5)) (.g 5 33 5)) (.g 15 23 5)) (.g 13 25 5))

def tree10_86_36 : Tree :=
  .n 83 (.n 72 (.n 11 (.s 11 72) (.s 3 8) (.n 66 (.s 6 66) (.n 71 (.s 1 71) (.n 58 (.s 14 58) (.s
  8 58) (.n 7 (.s 1 6) (.n 69 (.s 14 69) (.s 2 69) (.n 24 (.n 78 (.s 6 72) (.s 7 71) (.n 33 (.s 9
  24) (.s 33 33) (.g 5 33 5))) (.s 12 12) (.g 5 24 5))) (.g 7 11 5))) (.g 11 20 5)) (.g 11 15 5)))
  (.n 60 (.n 70 (.n 75 (.n 80 (.n 69 (.s 1 69) (.s 3 69) (.n 24 (.n 74 (.s 1 74) (.s 2 72) (.n 84
  (.s 1 83) (.s 12 72) (.n 36 (.s 24 36) (.s 36 36) (.n 81 (.s 1 80) (.n 79 (.s 1 79) (.s 2 79)
  (.n 11 (.n 17 (.s 6 11) (.n 22 (.s 11 11) (.n 39 (.n 50 (.s 11 39) (.s 22 50) (.g 5 5 5)) (.s 17
  22) (.g 5 39 5)) (.g 22 22 5)) (.g 17 17 5)) (.s 3 8) (.n 28 (.s 4 24) (.n 56 (.s 4 56) (.s 28
  28) (.g 5 11 5)) (.g 11 28 5)))) (.g 5 36 5))))) (.s 12 12) (.g 5 24 5))) (.s 8 72) (.g 20 20
  5)) (.s 3 72) (.g 15 20 5)) (.s 2 70) (.g 10 20 5)) (.s 12 60) (.g 5 15 5)) (.n 16 (.n 17 (.s 1
  16) (.n 22 (.s 6 16) (.n 19 (.n 25 (.s 6 19) (.s 3 22) (.n 7 (.s 1 6) (.n 30 (.s 14 16) (.s 8
  22) tree10_86_35) (.g 7 25 5))) (.s 2 17) (.g 5 19 5)) (.g 10 22 5)) (.g 15 17 5)) (.s 8 8) (.g
  16 16 5))) (.n 75 (.n 80 (.n 71 (.s 4 71) (.s 12 71) (.n 7 (.s 1 6) (.n 19 (.n 86 (.s 6 80) (.s
  3 83) (.n 23 (.s 4 19) (.n 60 (.n 41 (.s 19 41) (.n 76 (.s 1 75) (.s 7 76) (.n 18 (.s 1 18) (.s
  18 23) (.g 18 18 5))) (.g 5 41 5)) (.s 23 60) (.g 5 15 5)) (.g 23 23 5))) (.s 7 12) (.g 5 19 5))
  (.g 5 10 7))) (.s 3 80) (.g 20 20 5)) (.s 8 75) (.g 15 20 5)) (.n 7 (.s 1 6) (.n 23 (.s 9 14)
  (.n 28 (.s 14 14) (.n 19 (.n 33 (.s 14 19) (.n 38 (.s 19 19) (.n 50 (.n 25 (.s 6 19) (.s 2 23)
  (.n 18 (.s 1 18) (.n 31 (.s 19 31) (.s 2 31) (.n 76 (.n 56 (.s 6 50) (.s 18 38) (.n 11 (.n 65
  (.s 11 65) (.n 26 (.s 26 50) (.s 2 26) (.n 71 (.n 60 (.s 11 60) (.n 67 (.s 4 67) (.s 2 65) (.n
  22 (.s 11 11) (.s 22 38) (.g 5 22 5))) (.g 5 15 5)) (.s 33 38) (.g 5 26 5))) (.g 5 20 5)) (.s 3
  8) (.g 5 11 5))) (.s 38 38) (.g 5 31 5))) (.g 18 25 5))) (.s 12 38) (.g 5 5 5)) (.g 5 38 5)) (.g
  10 33 5)) (.s 7 12) (.g 5 19 5)) (.g 15 28 5)) (.g 20 23 5)) (.g 7 20 7))

def tree10_86_37 : Tree :=
  .n 64 (.n 60 (.s 4 60) (.n 68 (.s 4 64) (.s 8 60) (.n 6 (.n 7 (.s 1 6) (.n 14 (.n 18 (.s 4 14)
  (.n 50 (.s 14 50) (.n 58 (.s 6 58) (.s 2 58) (.n 9 (.n 13 (.s 1 13) (.n 55 (.s 9 55) (.n 15 (.s
  1 14) (.s 2 13) (.n 3 (.s 1 3) (.n 70 (.s 6 64) (.n 78 (.s 14 64) (.s 8 70) (.n 28 (.s 14 14)
  (.n 32 (.s 32 32) (.s 18 32) (.n 77 (.n 83 (.s 6 77) (.s 13 70) (.n 11 (.n 12 (.s 1 11) (.n 19
  (.n 38 (.s 19 19) (.s 12 38) (.g 5 38 5)) (.s 7 12) (.g 19 19 5)) (.n 26 (.n 31 (.n 57 (.s 26
  31) (.s 2 55) (.g 5 12 5)) (.s 3 28) (.g 12 31 5)) (.s 2 26) (.g 12 26 5))) (.s 2 11) (.g 11 32
  5))) (.s 7 70) (.g 5 32 5))) (.g 10 28 5))) (.g 15 15 5)) (.g 3 15 5))) (.g 5 10 5)) (.g 5 13
  5)) (.s 2 7) (.g 9 9 5))) (.g 5 5 5)) (.g 10 18 5)) (.s 7 7) (.g 14 14 5)) (.g 5 7 7)) (.s 2 6)
  (.g 10 10 6))) (.g 10 10 5)) (.n 68 (.n 72 (.s 4 68) (.s 8 64) (.n 16 (.n 32 (.s 16 16) (.s 32
  32) (.n 3 (.s 1 3) (.n 67 (.s 1 67) (.s 3 64) (.n 17 (.s 1 16) (.n 15 (.s 1 15) (.s 2 15) (.n 12
  (.s 4 12) (.n 34 (.s 34 34) (.s 17 17) (.n 84 (.s 16 68) (.n 82 (.n 14 (.s 14 68) (.s 2 12) (.n
  86 (.s 4 82) (.s 2 84) (.g 14 32 5))) (.s 2 82) (.g 10 32 5)) (.g 10 34 5))) (.g 12 15 5))) (.g
  10 17 5))) (.g 3 5 3))) (.s 8 8) (.g 16 16 5))) (.n 60 (.n 56 (.s 4 56) (.s 8 56) (.n 6 (.n 66
  (.s 6 60) (.s 2 64) (.n 16 (.n 7 (.s 1 6) (.n 32 (.s 16 16) (.s 32 32) (.n 3 (.s 1 3) (.n 11 (.n
  76 (.s 16 60) (.s 8 68) (.n 15 (.s 1 15) (.s 7 8) (.n 70 (.n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9)
  (.n 50 (.n 82 (.n 81 (.s 1 81) (.s 13 68) (.n 36 (.n 86 (.s 4 82) (.s 18 68) (.n 14 (.s 14 36)
  (.s 7 7) (.g 14 32 5))) (.s 18 18) (.g 5 36 5))) (.s 18 64) (.g 10 32 5)) (.s 18 50) (.g 5 5 5))
  (.g 18 18 5)) (.g 13 13 5)) (.s 2 7) (.n 17 (.s 1 16) (.n 81 (.s 11 70) (.s 17 64) (.g 9 32 5))
  (.g 9 17 5))) (.s 2 68) (.g 15 15 5)))) (.s 3 8) (.g 5 11 5)) (.g 3 5 3))) (.g 5 5 7)) (.s 8 8)
  (.g 10 16 5))) (.s 2 6) (.g 6 10 5))) (.s 8 60) (.g 10 10 5)) tree10_86_34) (.n 6 (.n 12 (.s 6
  6) (.n 14 (.n 20 (.s 6 14) (.s 8 12) (.n 3 (.s 1 3) (.n 15 (.s 1 14) (.s 3 12) (.n 9
  tree10_86_36 (.s 3 9) (.g 9 15 5))) (.g 20 20 3))) (.s 2 12) (.g 10 14 5)) (.g 12 12 5)) (.s 2
  6) (.g 6 10 6))

def tree10_86_38 : Tree :=
  .n 14 (.n 18 (.s 4 14) (.n 28 (.s 14 14) (.n 56 (.n 10 (.s 4 10) (.s 10 18) (.n 26 (.n 60 (.s 4
  56) (.n 82 (.s 26 56) (.n 58 (.n 84 (.s 26 58) (.s 2 82) (.g 10 10 8)) (.s 2 58) (.g 8 10 5))
  (.g 8 10 8)) (.g 10 10 5)) (.s 2 26) (.g 10 26 5))) (.s 28 28) (.g 8 8 5)) (.g 8 28 5)) (.g 18
  18 5)) (.n 7 (.n 28 (.n 6 (.s 1 6) (.n 56 (.s 28 28) (.n 50 (.n 3 (.s 1 3) (.s 3 3) (.n 32 (.s 4
  28) (.n 46 (.s 4 46) (.s 14 32) (.g 3 3 5)) (.g 3 5 3))) (.s 6 50) (.g 5 5 5)) (.g 8 8 5)) (.g 6
  6 8)) (.s 14 14) (.g 8 28 5)) (.s 7 7) (.g 5 7 8)) (.n 51 (.n 50 (.s 1 50) (.n 52 (.s 1 51) (.s
  2 50) (.n 3 (.s 1 3) (.n 6 (.n 53 (.n 59 (.s 6 53) (.n 56 (.n 62 (.s 6 56) (.s 3 59) (.g 8 14
  5)) (.s 3 56) (.g 8 8 5)) (.g 5 14 5)) (.s 3 50) (.g 5 8 5)) (.s 3 3) (.g 6 6 5)) (.g 14 14 3)))
  (.g 5 5 5)) (.n 53 (.n 49 (.s 4 49) (.s 2 49) (.n 3 (.s 1 3) (.n 6 (.n 59 (.s 6 53) (.n 56 (.n
  62 (.s 6 56) (.s 3 59) (.g 8 14 5)) (.s 3 56) (.g 8 8 5)) (.g 5 14 5)) (.s 3 3) (.g 14 14 6))
  (.g 3 49 3))) (.s 2 51) (.g 5 8 5)) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 10 (.s 4 6) (.s 3 7)
  (.n 28 (.n 56 (.s 28 28) (.n 53 (.n 59 (.s 6 53) (.s 3 56) (.g 5 14 5)) (.s 3 53) (.g 5 8 5))
  (.g 8 8 5)) (.n 26 (.n 56 (.n 22 (.s 4 22) (.n 50 (.s 6 50) (.s 22 28) (.g 5 5 5)) (.g 14 22 5))
  (.s 28 28) (.g 8 8 5)) (.s 2 26) (.g 10 26 5)) (.g 8 28 5))) (.g 5 7 8)) (.s 3 3) (.g 5 6 5))
  (.g 3 8 5)))

def tree10_86_39 : Tree :=
  .n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 35 (.n 70 (.s 35 35) (.n 75 (.n 40 (.s 35 40) (.n 30
  (.n 65 (.s 30 35) (.s 5 65) (.n 38 (.n 42 (.s 4 38) (.s 2 40) (.n 10 (.n 15 (.s 15 15) (.n 74
  (.s 1 74) (.n 9 (.s 1 9) (.n 69 (.n 68 (.s 1 68) (.s 2 68) (.n 36 (.s 1 35) (.n 85 (.s 10 75)
  (.s 15 70) (.n 34 (.s 1 34) (.s 2 34) (.n 6 (.s 4 6) (.s 6 9) (.g 3 34 6)))) (.g 8 36 3))) (.s 5
  69) (.g 3 42 3)) (.g 9 9 3)) (.g 8 42 3)) (.g 3 15 3)) (.s 5 5) (.g 8 10 3))) (.s 2 38) (.g 3 38
  3))) (.s 30 40) (.g 3 3 3)) (.g 8 8 3)) (.s 5 70) (.g 3 8 8)) (.g 3 3 8)) (.n 30 (.n 40 (.n 70
  (.s 30 40) (.s 35 35) (.g 3 3 8)) (.s 5 35) (.g 8 8 3)) (.s 5 30) (.g 3 3 3)) (.g 3 8 3))) (.n
  76 (.n 77 (.s 1 76) (.n 80 (.s 4 76) (.n 75 (.s 1 75) (.s 2 75) (.n 3 (.s 1 3) (.s 3 77) (.g 3 8
  8))) (.g 8 8 8)) (.g 5 8 8)) (.n 74 (.n 78 (.s 4 74) (.s 2 76) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1
  6) (.n 80 (.s 6 74) (.n 9 (.n 73 (.s 1 73) (.s 3 73) (.n 10 (.s 1 9) (.s 3 7) (.n 82 (.n 83 (.s
  1 82) (.s 3 80) (.n 14 (.n 23 (.s 9 14) (.n 25 (.n 11 (.s 11 14) (.n 20 (.s 6 14) (.s 3 20) (.n
  13 (.s 1 13) (.s 2 11) (.g 13 20 5))) (.g 8 11 8)) (.s 2 23) (.g 8 25 5)) (.g 10 23 5)) (.s 7 7)
  (.g 5 14 8))) (.s 2 80) (.g 8 10 8)))) (.s 2 7) (.g 5 9 8)) (.g 8 8 8)) (.g 7 7 8)) (.s 3 3) (.g
  6 8 8)) (.n 37 (.s 37 37) (.n 70 (.s 4 70) (.n 33 (.n 34 (.s 1 33) (.n 32 (.s 1 32) (.s 2 32)
  (.g 3 5 3)) (.g 5 5 3)) (.s 33 37) (.g 5 33 5)) (.g 3 3 8)) (.g 5 8 3)))) (.s 2 74) (.g 5 5 8))
  tree10_86_38)

def tree10_86_40 : Tree :=
  .n 12 (.n 24 (.s 12 12) (.n 22 (.n 10 (.s 10 12) (.n 26 (.s 4 22) (.s 2 24) (.n 34 (.s 12 22)
  (.s 10 24) (.n 18 (.s 4 18) (.n 9 (.n 3 (.s 3 9) (.n 13 (.s 4 9) (.s 3 10) (.g 13 13 1)) (.g 1 1
  3)) (.s 9 9) (.g 9 9 1)) (.g 8 18 1)))) (.g 1 1 1)) (.s 2 22) (.n 6 (.s 6 6) (.n 3 (.n 7 (.s 3
  4) (.n 13 (.n 17 (.s 4 13) (.s 7 17) (.g 1 8 1)) (.s 6 7) (.g 1 13 1)) (.g 7 7 1)) (.s 3 3) (.n
  26 (.n 30 (.s 4 26) (.s 6 24) (.g 3 3 3)) (.s 2 24) (.g 1 1 3))) (.g 6 8 1))) (.g 8 8 1)) (.n 10
  (.n 24 (.n 6 (.s 4 6) (.s 6 6) (.n 20 (.s 4 20) (.n 14 (.s 4 10) (.s 2 12) (.n 5 (.s 5 5) (.n 28
  (.s 4 24) (.n 15 (.n 30 (.s 15 15) (.s 2 28) (.g 8 14 1)) (.s 5 15) (.g 1 6 1)) (.g 6 14 1)) (.g
  1 5 1))) (.g 6 6 1))) (.s 12 12) (.g 8 8 1)) (.s 2 10) (.g 1 1 1)) (.n 14 (.n 10 (.s 4 10) (.n
  28 (.s 14 14) (.n 18 (.s 4 14) (.s 10 18) (.n 38 (.n 24 (.s 14 24) (.n 34 (.s 4 34) (.s 10 24)
  (.g 8 18 1)) (.g 8 8 1)) (.s 10 28) (.g 12 18 1))) (.g 8 12 1)) (.g 1 1 1)) (.n 28 (.n 24 (.s 4
  24) (.n 32 (.s 4 28) (.n 10 (.n 18 (.s 10 18) (.s 14 18) (.n 38 (.s 10 28) (.s 14 24) (.g 12 18
  1))) (.s 10 14) (.g 1 1 1)) (.g 12 12 1)) (.g 8 8 1)) (.s 14 14) (.g 8 12 1)) (.n 17 (.n 34 (.s
  17 17) (.n 32 (.n 36 (.s 4 32) (.s 2 34) (.g 14 14 1)) (.s 2 32) (.g 12 12 1)) (.g 12 14 1)) (.n
  34 (.n 30 (.s 4 30) (.n 28 (.n 32 (.s 4 28) (.s 2 30) (.g 12 12 1)) (.s 2 28) (.g 8 12 1)) (.g 8
  14 1)) (.s 17 17) (.g 12 14 1)) (.g 1 8 1)))

def tree10_86_41 : Tree :=
  .n 38 (.s 38 40) (.s 38 39) (.n 79 (.s 1 78) (.s 2 77) (.n 5 (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n
  73 (.s 5 73) (.n 3 (.n 43 (.s 3 40) (.n 45 (.s 5 40) (.s 2 43) (.n 81 (.s 3 78) (.n 83 (.s 5 78)
  (.s 2 81) (.n 20 (.s 20 20) (.s 10 10) (.n 8 (.s 3 5) (.s 2 6) (.n 80 (.s 40 40) (.n 7 (.n 74
  (.n 47 (.s 7 40) (.n 75 (.s 1 74) (.s 2 73) (.n 35 (.s 5 35) (.n 12 (.s 5 7) (.s 2 10) (.n 33
  (.s 7 33) (.s 2 33) (.n 69 (.s 5 69) (.n 11 (.n 18 (.s 7 11) (.n 9 (.n 31 (.s 9 31) (.n 13 (.n
  27 (.s 13 27) (.n 34 (.s 34 40) (.s 34 35) (.n 17 (.n 22 (.s 5 17) (.s 22 47) (.n 29 (.s 11 29)
  (.s 2 27) (.g 22 29 4))) (.s 10 17) (.g 17 34 4))) (.g 20 27 4)) (.s 13 18) (.g 13 38 4)) (.g 12
  31 4)) (.s 9 9) (.g 4 9 4)) (.g 18 33 4)) (.s 11 69) (.g 4 11 8)) (.g 4 33 4)))) (.g 8 35 4)))
  (.g 4 47 4)) (.s 6 74) (.g 4 38 4)) (.s 7 73) (.g 7 20 7)) (.g 8 8 8))))) (.g 4 45 4))) (.g 4 43
  4)) (.s 3 3) (.g 3 3 4)) (.g 4 37 4)) (.g 10 37 4)) (.g 6 41 4)) (.n 3 (.n 10 (.n 6 (.s 3 3) (.n
  9 (.s 1 9) (.n 75 (.s 3 75) (.s 2 75) (.n 7 (.s 3 7) (.s 2 5) (.n 12 (.n 15 (.s 3 12) (.s 6 9)
  (.g 4 15 7)) (.s 6 6) (.g 7 12 7)))) (.g 9 38 4)) (.g 6 41 4)) (.s 5 5) (.g 10 37 4)) (.s 2 3)
  (.g 3 3 4)) (.g 4 5 4)))

def tree10_86_42 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 7 (.n 47 (.s 7 40) (.n 42 (.n
  35 (.s 7 35) (.n 30 (.s 10 30) (.s 5 30) (.n 3 (.s 3 7) (.s 2 3) (.g 3 3 3))) (.g 11 35 4)) (.s
  5 42) (.g 4 42 4)) (.g 4 11 4)) (.s 2 5) (.g 11 11 7))) (.g 9 37 4)) (.g 4 5 4)) (.n 5 (.n 20
  (.s 20 20) (.s 10 10) (.n 13 (.n 26 (.s 13 13) (.n 8 (.s 5 8) (.s 2 8) (.n 6 (.s 1 5) (.n 12 (.s
  1 12) (.s 2 10) (.n 52 (.n 45 (.s 5 40) (.s 6 39) (.n 65 (.s 13 52) (.s 26 39) (.n 29 (.n 42 (.s
  13 29) (.n 81 (.s 29 52) (.s 39 42) (.g 4 45 4)) (.g 4 42 4)) (.s 10 29) (.g 4 29 4)))) (.s 26
  26) (.g 8 12 4))) (.g 6 8 8))) (.g 20 26 4)) (.n 23 (.n 26 (.n 3 (.s 3 23) (.s 3 10) (.n 14 (.s
  14 26) (.n 27 (.s 1 26) (.s 13 14) (.g 27 27 3)) (.g 3 14 3))) (.s 13 13) (.g 20 26 4)) (.s 10
  13) (.g 23 23 4)) (.n 49 (.n 9 (.s 9 40) (.n 48 (.s 1 48) (.s 9 39) (.n 8 (.n 3 (.s 3 5) (.n 42
  (.n 82 (.s 40 42) (.n 84 (.s 42 42) (.s 2 82) (.g 4 48 4)) (.g 13 37 4)) (.s 3 39) (.g 4 42 4))
  (.g 4 13 3)) (.s 2 8) (.g 8 8 4))) (.g 9 37 4)) (.s 10 39) (.g 4 13 4)))) (.s 5 5) (.g 4 5 4))
  (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.g 4 5 4)) (.g 3 10 3)) (.n 3 (.n 8 (.n 5 (.s 3 5)
  (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 5) (.n 11 (.s 3 8) (.s 2 9) (.g 11 11 7))) (.g 9 37 4)) (.g
  4 5 4)) (.s 2 6) (.g 4 10 8)) (.s 3 3) (.g 3 10 3)) (.n 20 (.s 20 20) (.n 9 (.n 8 (.s 1 8) (.n
  18 (.s 9 9) (.s 2 18) (.n 12 (.n 28 (.s 12 28) (.s 8 20) (.g 18 28 4)) (.s 8 12) (.g 12 18 6)))
  (.g 4 10 8)) (.n 48 (.n 8 (.s 8 40) (.n 24 (.s 24 24) (.n 15 (.n 26 (.n 52 (.s 26 26) (.n 60 (.n
  75 (.s 15 60) (.n 23 (.n 83 (.s 23 60) (.s 8 75) (.g 10 41 4)) (.s 23 52) (.g 23 23 4)) (.g 6 37
  4)) (.s 8 52) (.g 6 6 6)) (.g 10 10 4)) (.s 2 24) (.g 4 26 6)) (.s 9 15) (.g 15 15 6)) (.g 6 24
  6)) (.g 4 10 8)) (.s 9 39) (.g 6 10 4)) (.g 9 37 4)) (.g 10 20 6)))

def tree10_86_43 : Tree :=
  .n 60 (.n 8 (.n 52 (.s 8 52) (.n 54 (.n 46 (.s 8 46) (.n 48 (.s 8 40) (.s 2 46) (.n 6 (.s 6 54)
  (.s 6 46) (.g 6 10 4))) (.g 4 10 4)) (.s 2 52) (.g 4 18 4)) (.g 10 10 4)) (.n 76 (.n 75 (.s 1
  75) (.n 77 (.s 1 76) (.s 2 75) (.n 6 (.n 46 (.s 6 40) (.n 54 (.s 6 54) (.s 8 46) (.g 4 18 4))
  (.g 4 10 4)) (.s 2 6) (.g 6 39 4))) (.g 4 39 4)) (.n 68 (.n 28 (.s 28 40) (.s 8 20) (.n 78 (.n
  38 (.s 38 40) (.s 38 38) (.n 74 (.n 75 (.s 1 74) (.n 6 (.s 6 68) (.s 2 6) (.n 77 (.s 1 77) (.s 2
  75) (.g 6 39 4))) (.g 4 39 4)) (.s 2 74) (.g 4 38 4))) (.s 2 76) (.g 18 28 4))) (.s 8 68) (.g 18
  18 4)) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.g 5 39 4)) (.g 3 4 4)) (.s 2 6) (.g 10 18
  6))) (.n 80 (.s 40 40) (.n 78 (.n 82 (.n 79 (.s 1 78) (.n 81 (.s 1 81) (.s 2 79) (.g 10 39 4))
  (.g 8 39 4)) (.s 2 80) (.g 8 10 8)) (.s 2 78) (.g 4 10 8)) (.g 8 8 8))) (.n 80 (.s 40 40) (.s 20
  60) (.n 30 (.n 6 (.n 3 (.s 3 3) (.n 46 (.s 6 40) (.n 44 (.n 38 (.s 6 38) (.n 8 (.n 5 (.s 1 5)
  (.s 2 3) (.n 22 (.s 8 22) (.s 2 20) (.g 18 22 5))) (.s 8 38) (.g 8 8 8)) (.g 10 38 4)) (.s 2 44)
  (.g 4 44 4)) (.g 4 10 4)) (.g 3 4 4)) (.n 8 (.n 54 (.n 46 (.s 8 46) (.n 44 (.n 52 (.s 8 44) (.s
  6 46) (.g 10 10 4)) (.s 2 44) (.g 4 44 4)) (.g 4 10 4)) (.s 6 54) (.g 4 18 4)) (.s 2 6) (.g 8 8
  8)) (.n 22 (.n 62 (.s 22 40) (.s 2 60) (.g 4 10 6)) (.s 2 20) (.g 10 22 6))) (.s 30 30) (.g 18
  30 4))) (.g 10 18 4)

def tree10_86_44 : Tree :=
  .n 18 (.n 22 (.s 18 22) (.s 2 20) (.n 58 (.s 18 40) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3)
  (.n 41 (.s 1 40) (.n 17 (.s 1 17) (.s 3 17) (.n 61 (.n 62 (.s 1 61) (.n 67 (.s 6 61) (.n 42 (.n
  59 (.n 21 (.s 21 21) (.s 20 21) (.n 65 (.s 6 59) (.s 2 65) (.g 4 21 5))) (.s 3 59) (.g 5 22 4))
  (.s 20 42) (.g 5 5 4)) (.g 5 22 5)) (.g 5 17 5)) (.s 3 58) (.g 4 17 5))) (.g 4 5 4))) (.g 3 4
  4)) (.n 3 (.n 12 (.n 52 (.s 12 40) (.s 6 52) (.n 10 (.n 8 (.s 8 10) (.s 2 6) (.n 5 (.s 5 5) (.n
  80 (.s 40 40) (.n 75 (.n 76 (.s 1 75) (.n 7 (.s 3 7) (.s 2 5) (.n 78 (.s 3 75) (.s 2 76) (.g 7
  39 4))) (.g 22 22 4)) (.s 5 75) (.g 4 39 4)) (.g 8 8 8)) (.g 4 8 5))) (.s 10 10) (.g 10 10 4)))
  (.s 6 6) (.n 56 (.n 38 (.s 18 38) (.s 20 38) (.n 74 (.s 18 56) (.n 76 (.n 75 (.s 1 75) (.n 37
  (.s 3 37) (.s 37 37) (.n 73 (.s 3 73) (.s 2 73) (.g 4 37 4))) (.g 4 39 4)) (.s 2 74) (.g 22 22
  4)) (.g 4 38 4))) (.s 2 56) (.g 12 12 4))) (.s 3 3) (.g 3 4 4)) (.n 56 (.n 74 (.s 18 56) (.n 76
  (.n 75 (.s 1 75) (.n 77 (.s 1 76) (.s 2 75) (.g 6 39 4)) (.g 4 39 4)) (.s 2 74) (.g 22 22 4))
  (.g 4 22 6)) (.s 2 56) (.g 4 4 6))) (.g 4 22 4))) (.s 2 18) (.n 10 (.n 5 (.s 5 5) (.n 3 (.n 7
  (.s 3 7) (.s 2 5) (.n 43 (.s 3 40) (.n 41 (.s 1 40) (.s 2 41) (.n 80 (.s 40 40) (.n 75 (.n 78
  (.s 3 75) (.s 2 78) (.g 7 39 4)) (.s 5 75) (.g 4 39 4)) (.g 7 41 4))) (.g 4 7 4))) (.s 2 3) (.g
  3 4 4)) (.n 41 (.s 1 40) (.n 50 (.s 10 40) (.n 9 (.s 1 9) (.s 9 41) (.n 82 (.n 42 (.s 40 42) (.n
  83 (.s 1 82) (.s 41 42) (.g 4 39 5)) (.g 5 5 4)) (.s 41 41) (.g 5 5 9))) (.g 5 5 5)) (.g 4 5
  4))) (.s 10 10) tree10_86_43)

def tree10_86_45 : Tree :=
  .n 22 (.s 1 22) (.n 24 (.s 1 23) (.s 2 22) (.n 5 (.n 8 (.s 3 5) (.s 2 6) (.n 44 (.n 21 (.s 21
  23) (.n 28 (.s 5 23) (.s 6 22) (.n 84 (.s 40 44) (.n 63 (.s 23 40) (.s 21 63) (.n 11 (.n 27 (.n
  14 (.s 3 11) (.n 34 (.s 11 23) (.n 38 (.s 11 27) (.n 48 (.n 72 (.n 12 (.s 1 11) (.s 2 12) (.n 19
  (.n 16 (.s 3 16) (.s 2 14) (.n 26 (.s 1 26) (.n 35 (.s 5 35) (.s 14 21) (.n 71 (.s 1 71) (.n 13
  (.s 13 27) (.s 13 13) (.n 49 (.s 1 48) (.s 22 49) (.g 4 13 4))) (.g 4 35 4))) (.g 16 26 4))) (.s
  2 19) (.g 12 19 4))) (.s 34 38) (.g 20 20 4)) (.s 14 34) (.g 8 8 4)) (.g 4 38 4)) (.g 8 34 4))
  (.g 14 28 4)) (.s 6 21) (.g 4 27 4)) (.s 11 11) (.g 11 20 4))) (.g 24 28 4))) (.g 21 21 4)) (.s
  22 22) (.g 4 8 4))) (.n 75 (.n 72 (.s 3 72) (.n 76 (.s 1 75) (.n 17 (.s 17 23) (.s 5 17) (.n 78
  (.s 3 75) (.s 2 76) (.n 7 (.n 26 (.s 3 23) (.n 21 (.n 42 (.s 21 21) (.n 28 (.s 7 21) (.s 2 26)
  (.n 77 (.n 84 (.s 7 77) (.s 42 42) (.g 24 28 4)) (.s 5 72) (.g 17 28 4))) (.g 4 42 4)) (.s 5 21)
  (.g 21 21 4)) (.g 20 26 4)) (.s 2 5) (.g 7 39 4)))) (.g 20 24 4)) (.g 20 20 4)) (.s 5 75) (.g 4
  39 4)) (.n 8 (.n 48 (.s 8 40) (.n 42 (.n 50 (.s 8 42) (.s 2 48) (.g 5 5 5)) (.s 6 42) (.g 5 5
  4)) (.g 4 4 5)) (.s 2 6) (.g 5 5 8)))) (.g 20 22 4)

def tree10_86_46 : Tree :=
  .n 74 (.n 75 (.s 1 74) (.n 73 (.s 1 73) (.s 2 73) (.n 37 (.s 3 37) (.n 77 (.s 3 74) (.s 2 75)
  (.n 41 (.s 1 40) (.n 43 (.s 3 40) (.s 2 41) (.n 34 (.s 34 40) (.s 34 41) (.n 86 (.n 12 (.s 12
  74) (.s 6 6) (.n 78 (.n 83 (.s 3 83) (.n 79 (.s 1 78) (.n 8 (.s 8 78) (.s 2 6) (.n 5 (.n 38 (.s
  38 40) (.s 37 38) (.n 82 (.n 81 (.s 1 81) (.s 2 79) (.n 10 (.s 5 5) (.n 70 (.n 85 (.s 1 85) (.s
  2 83) (.n 35 (.s 5 35) (.s 2 35) (.n 71 (.s 1 70) (.n 9 (.n 18 (.s 9 9) (.n 49 (.s 9 40) (.n 19
  (.n 21 (.s 19 21) (.n 11 (.n 29 (.s 11 29) (.n 30 (.s 11 19) (.s 30 41) (.n 23 (.n 31 (.s 9 31)
  (.s 2 29) (.n 22 (.s 1 22) (.s 22 49) (.g 22 31 4))) (.s 2 21) (.g 23 30 4))) (.g 12 29 4)) (.s
  10 11) (.g 11 34 4)) (.g 20 21 4)) (.s 18 19) (.g 19 34 4)) (.g 4 49 4)) (.g 18 35 4)) (.s 9 71)
  (.g 4 9 8)) (.g 4 35 4)))) (.s 10 70) (.g 4 34 4)) (.g 10 39 4))) (.s 2 80) (.g 12 38 4))) (.s 5
  75) (.g 4 5 8))) (.g 4 43 4)) (.g 12 39 4)) (.s 2 78) (.g 12 34 4))) (.s 6 80) (.g 20 34 4))))
  (.g 4 41 4))) (.g 4 37 4))) (.g 4 39 4)) (.s 6 74) (.n 23 tree10_86_45 (.n 21 (.n 22 (.s 1 21)
  (.n 24 (.s 3 21) (.s 2 22) (.n 18 (.s 3 18) (.n 41 (.s 1 40) (.s 18 23) (.n 5 (.n 8 (.s 3 5) (.s
  2 6) (.n 44 (.n 16 (.s 5 16) (.s 2 16) (.n 26 (.s 5 21) (.n 48 (.n 45 (.s 1 44) (.s 22 23) (.n 9
  (.n 49 (.s 1 48) (.s 23 26) (.n 13 (.n 34 (.s 13 21) (.n 68 (.n 77 (.s 9 68) (.n 75 (.n 79 (.n
  76 (.s 1 75) (.n 42 (.s 21 21) (.s 34 42) (.n 78 (.s 1 78) (.s 2 76) (.g 4 42 4))) (.g 20 24 4))
  (.s 2 77) (.g 8 39 4)) (.s 2 75) (.g 4 39 4)) (.g 4 41 4)) (.s 34 34) (.g 16 20 4)) (.g 8 34 4))
  (.s 13 13) (.g 4 13 4))) (.s 9 9) (.g 4 9 4))) (.s 22 26) (.g 8 8 4)) (.g 16 26 4))) (.s 22 22)
  (.g 4 8 4))) (.s 5 18) (.g 4 5 4))) (.g 18 24 4))) (.g 20 22 4)) (.s 2 21) (.g 21 21 4)) (.n 78
  (.n 38 (.s 38 40) (.n 19 (.n 21 (.s 19 21) (.n 59 (.s 19 40) (.s 21 38) (.g 4 23 4)) (.g 21 21
  4)) (.s 19 19) (.g 19 23 4)) (.g 4 38 4)) (.s 2 78) (.g 23 23 4)))

def tree10_86_47 : Tree :=
  .n 39 (.s 1 39) (.n 41 (.s 1 40) (.s 2 39) (.n 37 (.n 77 (.s 37 40) (.n 38 (.s 1 37) (.s 38 39)
  (.n 3 (.s 3 37) (.n 74 (.s 37 37) (.s 3 74) (.g 4 38 4)) (.g 3 3 4))) (.g 4 41 4)) (.s 2 37) (.n
  78 (.n 77 (.s 1 77) tree10_86_41 (.g 4 41 4)) (.s 39 39) tree10_86_42))) (.n 20 (.s 20 20)
  tree10_86_44 (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 41 (.s 1 40) (.n 80 (.s 40 40) (.n
  83 (.n 84 (.s 1 83) (.n 42 (.n 48 (.s 6 42) (.n 43 (.s 1 42) (.s 2 41) (.n 7 (.s 1 6) (.s 7 41)
  (.g 4 7 4))) (.g 4 4 5)) (.s 42 42) (.g 5 5 4)) (.g 5 39 5)) (.s 3 80) (.g 4 39 5)) (.g 20 20
  5)) (.g 4 5 4))) (.g 3 4 4)) (.n 3 (.n 80 (.s 40 40) tree10_86_46 (.n 8 (.n 5 (.s 3 5) (.n 7 (.s
  1 7) (.s 2 5) (.g 4 20 7)) (.g 20 20 5)) (.s 2 6) (.g 8 8 8))) (.s 3 3) (.g 3 4 4)) (.n 74 (.n
  75 (.s 1 74) (.n 77 (.n 3 (.s 3 74) (.n 72 (.n 73 (.s 1 72) (.s 2 73) (.n 5 (.s 5 72) (.s 2 3)
  (.g 5 20 6))) (.s 3 72) (.g 20 20 4)) (.g 3 4 4)) (.s 2 75) (.g 6 39 4)) (.g 4 39 4)) (.n 72 (.n
  3 (.n 75 (.s 3 72) (.n 37 (.s 3 37) (.s 37 37) (.n 73 (.s 1 72) (.s 2 73) (.g 4 37 4))) (.g 4 39
  4)) (.n 77 (.n 5 (.s 5 72) (.s 2 3) (.n 76 (.s 1 76) (.s 2 74) (.g 5 39 4))) (.s 3 74) (.g 6 39
  4)) (.g 3 4 4)) (.s 2 72) (.g 20 20 4)) (.g 6 20 6))))

def tree10_86_48 : Tree :=
  .n 8 (.n 16 (.s 8 8) (.n 32 (.s 8 32) (.s 16 16) (.n 20 (.s 20 20) (.n 10 (.n 18 (.s 8 10) (.s 2
  16) (.n 5 (.s 5 5) (.n 30 (.s 10 30) (.n 3 (.n 6 (.s 3 3) (.n 13 (.s 3 10) (.n 37 (.s 3 37) (.n
  12 (.n 50 (.s 10 40) (.s 13 37) (.n 24 (.s 12 12) (.s 6 24) (.g 18 24 1))) (.s 6 6) (.g 12 12
  1)) (.g 1 4 4)) (.g 1 4 1)) (.g 4 6 1)) (.s 2 3) (.g 4 4 3)) (.g 4 18 1)) (.g 5 5 1))) (.s 10
  10) (.g 1 1 1)) (.g 4 20 1))) (.g 4 4 1)) (.n 10 (.n 16 (.n 6 (.s 6 10) (.s 2 6) (.n 20 (.s 10
  10) (.n 56 (.s 16 40) (.n 18 (.n 58 (.s 18 40) (.s 2 56) (.g 4 6 6)) (.s 2 18) (.g 4 6 1)) (.g 4
  4 6)) (.g 6 6 1))) (.s 8 8) (.g 4 4 1)) (.s 2 8) (.g 1 1 1)) (.n 20 (.s 20 20) (.n 80 (.s 40 40)
  (.n 10 (.n 3 (.n 13 (.s 3 10) (.n 37 (.s 3 37) (.n 17 (.n 24 (.n 41 (.s 17 24) (.n 7 (.s 3 7)
  (.s 7 13) (.n 43 (.s 3 40) (.s 2 41) (.g 4 7 4))) (.g 1 8 4)) (.s 13 24) (.g 8 8 1)) (.s 17 20)
  (.g 1 8 1)) (.g 1 4 4)) (.g 1 4 1)) (.n 17 (.n 34 (.s 17 17) (.n 37 (.n 5 (.s 5 5) (.s 2 3) (.n
  77 (.s 37 40) (.s 3 77) (.g 5 8 8))) (.s 3 34) (.g 1 4 4)) (.g 1 1 4)) (.s 3 17) (.g 1 8 1)) (.n
  30 (.s 10 30) (.n 28 (.n 12 (.s 12 28) (.n 14 (.s 14 14) (.s 2 12) (.g 3 3 1)) (.g 1 3 1)) (.s 2
  28) (.g 1 3 3)) (.g 3 3 3))) (.s 10 10) (.g 1 1 1)) (.g 8 8 8)) (.g 4 8 1))

def tree10_86_49 : Tree :=
  .n 6 (.s 1 5) (.n 25 (.s 5 20) (.s 6 19) (.n 3 (.n 8 (.s 3 5) (.s 2 6) (.n 80 (.n 17 (.s 3 17)
  (.s 2 17) (.n 85 (.s 5 80) (.n 66 (.n 61 (.s 5 61) (.n 65 (.s 1 65) (.n 79 (.s 1 79) (.s 6 79)
  (.n 83 (.s 3 80) (.s 2 83) (.n 34 (.n 39 (.s 5 34) (.n 22 (.n 26 (.n 11 (.s 11 11) (.n 44 (.s 22
  22) (.n 48 (.s 22 26) (.n 46 (.s 20 26) (.s 2 44) (.n 86 (.s 20 66) (.n 43 (.n 47 (.n 50 (.s 3
  47) (.s 2 48) (.n 9 (.s 9 34) (.s 2 9) (.g 9 9 4))) (.s 39 47) (.g 4 47 4)) (.s 43 43) (.g 4 43
  4)) (.g 8 46 4))) (.g 8 8 4)) (.g 4 8 4)) (.g 4 11 8)) (.s 26 39) (.g 21 26 4)) (.s 22 39) (.g
  22 25 4)) (.g 8 39 4)) (.s 6 34) (.g 17 34 4)))) (.g 8 25 4)) (.g 4 25 4)) (.s 19 66) (.g 17 17
  4)) (.g 4 17 8))) (.s 40 40) (.g 8 8 8))) (.s 3 3) (.n 38 (.n 39 (.s 1 38) (.n 33 (.s 5 33) (.s
  6 33) (.n 37 (.s 1 37) (.s 2 37) (.n 10 (.s 5 5) (.n 9 (.n 30 (.n 49 (.n 60 (.s 30 30) (.n 68
  (.s 30 38) (.n 66 (.n 58 (.s 9 49) (.s 2 58) (.n 17 (.s 17 49) (.s 2 17) (.g 17 17 3))) (.s 2
  66) (.g 21 21 3)) (.g 3 33 4)) (.g 3 33 3)) (.s 10 39) (.g 4 21 3)) (.s 10 30) (.g 3 3 3)) (.s 9
  10) (.g 4 9 3)) (.g 3 10 3)))) (.g 3 4 4)) (.s 2 38) (.g 3 3 4)))) (.n 59 (.n 58 (.s 1 58) (.n
  60 (.s 1 59) (.s 2 58) (.g 6 6 6)) (.g 4 6 6)) (.s 19 40) (.g 6 21 4))

def tree10_86_50 : Tree :=
  .n 5 tree10_86_49 (.n 10 (.s 10 10) (.s 5 5) (.n 6 (.n 3 (.s 3 3) (.s 2 3) (.n 38 (.n 32 (.s 6
  32) (.n 37 (.s 1 37) (.s 5 32) (.g 3 10 3)) (.g 4 4 3)) (.s 2 38) (.g 4 10 3))) (.n 46 (.n 45
  (.s 1 45) (.s 5 40) (.n 3 (.n 17 (.s 3 17) (.s 2 17) (.n 59 (.n 13 (.s 13 46) (.s 6 13) (.n 49
  (.s 3 46) (.n 9 (.n 55 (.s 9 46) (.s 6 49) (.g 10 13 4)) (.s 9 40) (.g 4 9 4)) (.g 4 13 4))) (.s
  19 40) (.g 10 17 4))) (.s 2 3) (.g 3 10 4))) (.s 6 40) (.g 4 10 4)) (.n 42 (.n 59 (.n 62 (.s 20
  42) (.n 60 (.s 1 59) (.s 2 60) (.g 6 6 6)) (.g 4 10 6)) (.s 19 40) (.g 6 21 4)) (.s 2 40) (.g 4
  6 4)))) (.n 42 (.n 41 (.s 1 41) (.n 22 (.s 20 22) (.s 19 22) (.n 59 (.n 84 (.s 42 42) (.n 65 (.n
  43 (.s 1 42) (.s 2 41) (.n 80 (.n 79 (.s 1 79) (.n 81 (.s 1 80) (.s 2 79) (.n 44 (.n 45 (.s 1
  44) (.n 36 (.s 36 44) (.n 9 (.n 48 (.n 50 (.s 9 50) (.n 74 (.s 9 65) (.n 57 (.s 9 48) (.n 37 (.n
  7 (.s 7 37) (.s 7 50) (.g 4 7 4)) (.s 37 37) (.g 4 37 5)) (.g 4 21 4)) (.g 21 21 4)) (.g 5 5 5))
  (.s 36 48) (.g 4 4 5)) (.s 9 36) (.g 4 5 9)) (.g 5 36 5)) (.g 4 45 4)) (.s 40 44) (.g 5 44 4)))
  (.g 4 43 4)) (.s 40 40) (.g 5 43 4))) (.s 19 65) (.g 4 21 5)) (.g 22 22 5)) (.s 19 40) (.g 5 22
  4))) (.g 4 5 4)) (.s 2 40) (.g 5 5 4))

def tree10_86_51 : Tree :=
  .n 57 (.n 58 (.s 1 57) (.s 2 56) (.n 6 (.s 1 5) (.n 62 (.s 5 57) (.s 6 56) (.n 15 (.s 5 15) (.n
  13 (.n 7 (.s 7 13) (.n 26 (.s 13 13) (.n 22 (.n 11 (.s 11 11) (.s 11 15) (.g 11 19 4)) (.s 7 15)
  (.g 4 22 4)) (.g 4 26 4)) (.g 7 19 4)) (.s 2 13) (.g 13 13 4)) (.g 15 15 4))) (.g 4 6 6))) (.n
  55 (.n 54 (.s 1 54) (.s 2 54) (.n 3 (.n 17 (.s 3 17) (.s 17 40) (.n 58 (.s 3 55) (.s 2 56) (.n 6
  (.s 1 5) (.n 8 (.s 3 5) (.s 2 6) (.n 59 (.n 80 (.n 50 (.s 5 50) (.s 6 50) (.n 10 (.s 5 5) (.n 66
  (.n 7 (.s 7 59) (.n 14 (.s 14 66) (.s 7 7) (.g 4 14 4)) (.g 7 19 4)) (.s 10 56) (.g 17 17 4))
  (.g 8 10 4))) (.s 40 40) (.g 8 8 8)) (.s 2 57) (.g 8 19 4))) (.g 4 6 6)))) (.n 6 (.s 1 5) (.s 3
  3) (.n 60 (.s 5 55) (.s 3 57) (.g 6 6 6))) (.g 3 19 4))) (.s 2 55) (.g 4 19 4)) (.n 6 (.s 1 5)
  (.n 21 (.s 1 20) (.n 15 (.s 5 15) (.s 6 15) (.n 62 (.n 10 (.s 5 5) (.n 66 (.n 42 (.s 20 42) (.s
  2 40) (.n 3 (.n 61 (.s 1 61) (.s 21 40) (.n 25 (.s 5 20) (.n 31 (.s 31 31) (.s 6 25) (.n 82 (.s
  20 62) (.n 46 (.s 20 46) (.s 6 40) (.n 8 (.s 3 5) (.s 2 6) (.n 72 (.n 76 (.n 80 (.n 71 (.s 1 71)
  (.n 14 (.s 14 62) (.n 7 (.n 55 (.s 7 55) (.n 23 (.s 3 20) (.s 2 21) (.n 63 (.s 1 62) (.n 65 (.s
  1 65) (.s 2 63) (.n 18 (.s 18 62) (.n 74 (.n 73 (.s 1 72) (.s 2 71) (.n 37 (.s 37 37) (.s 18 37)
  (.g 4 37 4))) (.s 18 56) (.g 19 23 4)) (.g 15 18 4))) (.g 8 23 4))) (.g 4 19 4)) (.s 7 7) (.g 7
  7 4)) (.g 14 15 4)) (.g 8 31 4)) (.s 2 80) (.g 8 8 8)) (.s 6 76) (.g 4 8 8)) (.s 10 72) (.g 4 4
  8)))) (.g 19 31 4))) (.g 4 25 4))) (.s 3 3) (.g 3 15 3))) (.s 10 56) (.g 15 19 4)) (.g 10 15 4))
  (.s 6 56) (.g 15 15 4))) (.g 4 21 4)) (.g 6 19 4))

def tree10_86_52 : Tree :=
  .n 5 (.n 56 (.n 55 (.s 1 55) (.n 15 (.s 5 15) (.s 15 40) (.n 51 (.s 5 51) (.n 57 (.s 1 56) (.s 2
  55) (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 21 (.s 1 20) (.n 61 (.s 5 56) (.s 6 55) (.n 25 (.s 5 20)
  (.n 76 (.s 20 56) (.s 21 55) (.n 8 (.n 3 (.s 3 5) (.s 3 3) (.n 26 (.n 30 (.s 26 30) (.s 10 30)
  (.g 3 3 3)) (.s 25 26) (.g 26 26 3))) (.s 2 6) (.g 4 8 8))) (.g 4 25 4))) (.g 4 21 4)) (.g 10 15
  4)) (.g 6 19 4))) (.g 4 15 4))) (.g 4 19 4)) tree10_86_51 (.n 6 (.s 1 5) (.n 12 (.n 8 (.s 8 12)
  (.s 2 6) (.n 80 (.n 7 (.s 5 7) (.n 13 (.s 1 12) (.s 6 7) (.n 11 (.s 1 11) (.n 81 (.s 1 80) (.n
  70 (.n 58 (.s 12 58) (.n 64 (.n 59 (.s 5 59) (.n 48 (.n 53 (.s 5 48) (.s 6 53) (.g 8 13 4)) (.s
  11 48) (.g 8 8 4)) (.g 8 19 4)) (.s 6 58) (.g 13 19 4)) (.g 13 13 4)) (.s 11 70) (.g 19 19 4))
  (.g 4 13 8)) (.g 11 13 4))) (.n 46 (.n 17 (.s 5 12) (.n 75 (.s 5 75) (.n 58 (.s 12 46) (.s 17
  58) (.g 7 19 4)) (.g 4 7 8)) (.g 7 17 4)) (.s 6 40) (.g 7 7 4))) (.s 40 40) (.g 8 8 8))) (.s 6
  6) (.g 12 12 4)) (.g 4 4 6))) (.n 10 (.s 10 10) (.s 5 5) (.n 6 (.n 3 (.s 3 3) (.s 2 3) (.n 38
  (.n 32 (.s 6 32) (.n 37 (.s 1 37) (.s 5 32) (.g 3 10 3)) (.g 4 4 3)) (.s 2 38) (.g 4 10 3))) (.n
  46 (.n 45 (.s 1 45) (.s 5 40) (.n 3 (.n 7 (.n 8 (.s 1 7) (.s 2 6) (.n 80 (.n 81 (.s 1 80) (.n 79
  (.s 1 79) (.s 2 79) (.n 39 (.s 7 39) (.n 37 (.n 44 (.s 7 37) (.s 5 39) (.g 4 8 4)) (.s 2 37) (.g
  10 37 4)) (.g 8 39 4))) (.g 4 45 4)) (.s 40 40) (.g 8 8 8))) (.s 2 5) (.n 43 (.s 3 43) (.n 49
  (.s 3 46) (.s 6 43) (.g 7 10 4)) (.g 4 7 4))) (.s 2 3) (.g 3 10 4))) (.s 6 40) (.g 4 10 4)) (.n
  42 (.n 62 (.s 20 42) (.n 57 (.n 56 (.s 1 56) (.n 58 (.s 1 57) (.s 2 56) (.g 4 6 6)) (.g 4 4 6))
  (.s 5 57) (.g 6 19 4)) (.g 4 10 6)) (.s 2 40) (.g 4 6 4)))) (.n 42 (.n 41 (.s 1 41) (.n 43 (.s 1
  42) (.s 2 41) (.n 80 (.n 79 (.s 1 79) (.n 38 (.s 38 42) (.s 2 38) (.n 82 (.n 83 (.s 1 82) (.n 81
  (.s 1 80) (.s 2 79) (.n 22 (.s 20 22) (.n 11 (.n 63 (.n 9 (.s 9 11) (.n 74 (.s 11 63) (.s 9 74)
  (.g 4 38 4)) (.g 4 5 9)) (.s 22 41) (.g 4 19 5)) (.s 11 11) (.g 11 38 4)) (.g 19 22 5))) (.g 5
  38 5)) (.s 41 41) (.g 4 38 5))) (.g 4 43 4)) (.s 40 40) (.g 5 43 4))) (.g 4 5 4)) (.s 2 40) (.g
  5 5 4))

def tree10_86_53 : Tree :=
  .n 32 (.n 74 (.s 32 42) (.n 33 (.s 1 32) (.s 33 41) (.n 5 (.n 6 (.s 1 5) (.n 85 (.s 5 80) (.s 6
  79) (.g 20 33 4)) (.g 6 43 4)) (.s 5 74) (.g 4 33 5))) (.g 4 38 4)) (.n 72 (.n 8 (.s 8 72) (.s 8
  32) (.n 9 (.n 30 (.s 30 42) (.s 2 30) (.n 73 (.s 1 72) (.s 32 41) (.n 21 (.s 21 21) (.n 33 (.s 9
  33) (.n 11 (.n 19 (.n 7 (.n 6 (.s 1 6) (.n 3 (.n 45 (.s 3 42) (.n 13 (.n 29 (.s 13 29) (.n 31
  (.s 11 31) (.s 2 29) (.n 14 (.s 1 13) (.n 18 (.s 1 18) (.s 14 18) (.g 18 31 4)) (.g 14 31 4)))
  (.g 20 29 4)) (.s 13 32) (.g 4 13 8)) (.g 4 45 4)) (.s 3 3) (.g 3 3 3)) (.g 6 43 4)) (.s 7 33)
  (.g 4 7 4)) (.s 2 19) (.g 19 30 4)) (.s 11 21) (.g 11 30 4)) (.g 8 33 4)) (.g 20 21 4)))) (.s 9
  32) (.g 4 9 8))) (.s 32 40) (.g 20 20 4)) (.n 84 (.s 42 42) (.n 5 (.n 6 (.s 1 5) (.n 3 (.n 45
  (.s 3 42) (.n 47 (.s 5 42) (.s 2 45) (.n 83 (.s 3 80) (.n 85 (.s 5 80) (.s 2 83) (.n 21 (.s 21
  21) (.n 15 (.n 8 (.s 3 5) (.s 2 6) (.n 44 (.n 37 (.s 5 37) (.n 39 (.s 3 39) (.s 2 37) (.n 14 (.s
  1 14) (.n 16 (.s 1 15) (.s 2 14) (.n 86 (.s 42 44) (.s 2 84) (.g 16 38 4))) (.g 14 39 4))) (.g 8
  37 4)) (.s 40 44) (.g 4 8 4))) (.s 6 15) (.g 15 38 4)) (.g 21 32 4))) (.g 4 47 4))) (.g 4 45 4))
  (.s 3 3) (.g 4 4 3)) (.g 6 43 4)) (.s 5 79) (.g 5 32 5)) (.g 20 32 4))

def tree10_86_54 : Tree :=
  .n 77 (.n 3 (.s 3 77) (.n 43 (.s 1 42) (.s 3 40) (.n 79 (.s 1 79) (.n 76 (.s 1 76) (.s 3 76) (.n
  6 (.n 74 (.s 6 74) (.n 72 (.n 8 (.s 8 72) (.n 81 (.s 1 80) (.s 2 79) (.n 11 (.n 22 (.s 11 11)
  (.n 24 (.n 5 (.s 1 5) (.s 2 3) (.n 18 (.s 6 18) (.s 18 22) (.g 18 18 5))) (.s 2 22) (.g 20 24
  4)) (.g 22 22 4)) (.s 3 8) (.g 11 38 4))) (.g 4 8 8)) (.s 2 72) (.g 20 20 4)) (.g 4 38 4)) (.s 3
  3) (.g 6 38 4))) (.g 4 43 4))) (.g 3 3 4)) (.n 79 (.s 1 79) (.s 2 77) (.n 43 (.s 1 42) (.n 3 (.n
  41 (.s 1 41) (.s 2 41) (.n 6 (.s 3 3) (.n 45 (.s 3 42) (.s 2 43) (.n 81 (.s 1 80) (.n 83 (.s 3
  80) (.s 2 81) (.n 5 (.n 10 (.s 5 5) (.n 47 (.s 5 42) (.n 7 (.n 8 (.s 1 7) (.s 2 6) (.n 39 (.s 3
  39) (.n 78 (.n 37 (.s 5 37) (.s 2 37) (.n 73 (.s 5 73) (.n 75 (.s 3 75) (.s 2 73) (.n 35 (.s 7
  35) (.n 74 (.n 12 (.s 5 7) (.s 2 10) (.n 84 (.s 42 42) (.n 11 (.n 44 (.n 31 (.s 11 31) (.n 21
  (.s 21 21) (.s 10 21) (.n 30 (.s 30 44) (.s 10 30) (.g 21 30 4))) (.g 12 31 4)) (.s 40 44) (.g 4
  8 4)) (.s 11 73) (.g 4 11 8)) (.g 8 12 8))) (.s 35 39) (.g 4 38 4)) (.g 8 35 4))) (.g 4 37 4)))
  (.s 39 39) (.g 8 38 4)) (.g 8 39 4))) (.s 7 40) (.g 7 20 7)) (.g 4 47 4)) (.g 10 41 4)) (.n 7
  (.n 10 (.s 3 7) (.s 5 5) (.g 10 41 4)) (.s 2 5) (.g 7 20 7)) (.g 4 5 4))) (.g 4 45 4))) (.g 6 41
  4))) (.s 3 40) (.g 3 3 4)) (.g 4 43 4))) (.n 41 (.s 1 41) (.n 43 (.s 1 42) (.s 2 41) (.n 79 (.s
  1 79) (.n 81 (.s 1 80) (.s 2 79) tree10_86_53) (.g 4 43 4))) (.g 4 41 4))

def tree10_86_55 : Tree :=
  .n 44 (.s 38 44) (.n 46 (.s 38 46) (.s 2 44) (.n 31 (.n 7 (.s 7 31) (.n 37 (.s 1 37) (.s 7 37)
  (.n 77 (.s 1 77) (.n 47 (.s 31 47) (.s 7 40) (.n 83 (.s 1 82) (.s 6 77) (.g 4 47 4))) (.g 8 37
  4))) (.g 7 7 4)) (.n 37 (.s 1 37) (.s 6 31) (.n 77 (.s 1 77) (.n 75 (.s 3 75) (.s 2 75) (.n 35
  (.s 3 35) (.n 5 (.n 79 (.s 1 78) (.s 2 77) (.n 83 (.s 1 82) (.s 6 77) (.n 9 (.n 14 (.s 5 9) (.n
  47 (.s 9 38) (.n 7 (.n 33 (.s 5 33) (.s 2 31) (.n 18 (.s 9 9) (.n 29 (.s 9 29) (.s 2 29) (.n 22
  (.n 65 (.n 11 (.s 11 11) (.n 56 (.s 9 56) (.n 13 (.s 9 13) (.s 2 11) (.n 58 (.s 7 58) (.s 2 56)
  (.g 13 13 4))) (.g 4 20 4)) (.g 4 11 8)) (.s 18 47) (.g 4 29 4)) (.s 18 22) (.g 22 29 4))) (.g
  18 33 4))) (.s 7 7) (.g 7 7 4)) (.g 4 47 4)) (.g 14 37 4)) (.s 9 31) (.g 9 42 4)))) (.s 5 35)
  (.g 5 5 4)) (.g 8 35 4))) (.g 8 37 4))) (.n 83 (.s 1 82) (.n 7 (.n 10 (.s 3 7) (.n 86 (.n 48 (.s
  38 48) (.n 39 (.s 1 38) (.s 39 44) (.n 75 (.s 3 75) (.n 77 (.s 1 77) (.s 2 75) (.n 37 (.s 1 37)
  (.n 85 (.s 1 84) (.s 2 83) (.n 11 (.n 22 (.s 11 11) (.s 22 22) (.g 22 31 4)) (.s 11 37) (.g 11
  42 4))) (.g 8 37 4))) (.g 4 39 4))) (.g 8 8 4)) (.s 10 76) (.g 8 46 4)) (.g 4 10 4)) (.s 7 76)
  (.g 7 7 4)) (.g 20 31 4)))) (.g 4 8 4)

def tree10_86_56 : Tree :=
  .n 37 (.n 74 (.s 37 37) (.n 9 (.n 72 (.n 76 (.n 34 (.s 3 34) (.s 6 34) (.n 43 (.s 37 43) (.s 40
  43) (.n 10 (.s 1 9) (.n 79 (.s 1 79) (.n 5 (.n 64 (.n 39 (.s 37 39) (.s 39 40) (.n 14 (.s 5 9)
  (.n 75 (.s 1 75) (.n 7 (.n 16 (.s 7 9) (.s 2 14) (.n 65 (.s 1 64) (.s 10 65) (.n 35 (.s 35 37)
  (.s 35 40) (.n 18 (.s 9 9) (.n 71 (.s 1 71) (.n 56 (.n 19 (.s 19 37) (.n 29 (.n 52 (.n 30 (.s 1
  29) (.s 10 30) (.n 23 (.s 23 29) (.n 66 (.s 29 37) (.n 41 (.n 48 (.s 7 41) (.s 18 48) (.g 4 12
  4)) (.s 18 23) (.g 4 41 4)) (.g 4 30 4)) (.g 23 30 4))) (.s 19 52) (.g 4 16 4)) (.s 10 19) (.g 4
  29 4)) (.g 19 34 4)) (.s 18 56) (.g 4 20 4)) (.g 4 35 4)) (.g 18 35 4))))) (.s 7 7) (.g 4 7 4))
  (.g 4 39 4)) (.g 14 39 4))) (.s 10 64) (.g 12 20 4)) (.s 5 5) (.g 5 5 4)) (.g 4 43 4)) (.g 10 43
  4)))) (.s 2 74) (.g 4 8 8)) (.s 2 72) (.g 20 20 4)) (.s 9 74) (.g 4 9 8)) (.g 4 38 4)) (.n 22
  (.n 11 (.s 11 11) (.n 5 (.n 17 (.s 5 17) (.s 6 11) (.g 4 17 8)) (.s 5 6) (.g 5 5 4)) (.g 11 38
  4)) (.n 11 (.n 15 (.n 44 (.n 33 (.s 11 33) (.n 45 (.s 1 44) (.n 5 (.n 49 (.s 5 44) (.n 9 (.n 18
  (.s 3 15) (.s 18 22) (.n 35 (.s 9 35) (.s 2 33) (.g 18 35 4))) (.s 9 40) (.g 4 9 8)) (.g 4 49
  4)) (.s 5 40) (.g 5 5 4)) (.g 4 45 4)) (.g 12 33 4)) (.s 22 22) (.g 4 8 4)) (.s 15 22) (.g 15 38
  4)) (.s 11 11) (.g 11 38 4)) (.n 31 (.n 62 (.s 31 31) (.n 25 (.n 56 (.s 25 31) (.s 6 56) (.g 4
  20 4)) (.s 25 37) (.g 20 25 4)) (.g 8 22 4)) (.s 6 31) (.g 22 31 4))) (.g 8 37 4)

def tree10_86_57 : Tree :=
  .n 70 (.n 10 (.s 10 70) (.n 35 (.s 35 35) (.n 5 (.n 71 (.s 1 70) (.s 6 71) (.n 67 (.s 3 67) (.s
  10 67) (.n 22 (.n 11 (.s 11 11) (.n 9 (.n 13 (.s 9 13) (.s 2 11) (.g 13 38 4)) (.s 2 9) (.g 9 38
  4)) (.g 4 11 8)) (.n 11 (.n 13 (.n 44 (.n 31 (.s 13 31) (.n 18 (.s 5 13) (.s 18 22) (.n 33 (.s
  11 33) (.s 2 31) (.g 18 33 4))) (.g 4 31 4)) (.s 22 22) (.g 4 8 4)) (.s 13 22) (.g 13 38 4)) (.s
  11 11) (.g 4 11 8)) (.n 29 (.n 58 (.s 29 29) (.n 19 (.n 48 (.s 19 29) (.s 10 48) (.g 4 12 4))
  (.s 19 58) (.g 19 20 4)) (.g 4 22 4)) (.s 6 29) (.g 22 29 4))))) (.s 5 5) (.g 4 5 4)) (.g 12 35
  4)) (.g 10 41 4)) (.n 11 (.n 15 (.n 35 (.n 72 (.n 76 (.n 10 (.s 1 10) (.n 5 (.n 60 (.n 30 (.s 5
  30) (.s 10 30) (.n 45 (.s 15 45) (.s 40 45) (.n 71 (.s 1 71) (.s 6 71) (.n 75 (.s 1 75) (.s 2
  75) (.n 37 (.s 35 37) (.s 37 40) (.n 14 (.s 1 14) (.n 73 (.s 1 72) (.n 56 (.n 21 (.s 21 35) (.n
  19 (.n 27 (.n 52 (.n 26 (.s 1 26) (.s 14 26) (.n 25 (.s 25 27) (.n 62 (.s 27 35) (.n 39 (.n 48
  (.n 44 (.s 5 39) (.n 9 (.s 9 39) (.n 54 (.s 15 39) (.s 10 44) (.n 18 (.s 1 18) (.s 9 9) (.g 4 18
  4))) (.g 4 9 4)) (.g 4 8 4)) (.s 14 48) (.g 4 12 4)) (.s 14 25) (.g 4 39 4)) (.g 4 26 4)) (.g 25
  26 4))) (.s 21 52) (.g 8 12 4)) (.s 6 21) (.g 12 27 4)) (.s 2 19) (.g 19 20 4)) (.g 21 30 4))
  (.s 14 56) (.g 4 20 4)) (.g 4 37 4)) (.g 14 37 4))))))) (.s 10 60) (.g 8 20 4)) (.s 5 5) (.g 4 5
  4)) (.g 10 41 4)) (.s 6 70) (.g 4 8 8)) (.s 2 70) (.g 20 20 4)) (.s 35 35) (.g 12 35 4)) (.s 15
  70) (.g 4 15 8)) (.s 11 70) (.g 4 11 8)) (.n 34 (.n 31 (.s 3 31) (.n 9 (.n 10 (.s 1 9) (.n 18
  (.s 9 9) (.n 43 (.s 9 34) (.n 30 (.n 13 (.n 74 (.n 26 (.s 13 13) (.n 44 (.s 30 44) (.s 18 26)
  (.g 4 8 4)) (.g 12 26 4)) (.s 31 43) (.g 4 38 4)) (.s 13 18) (.g 13 38 4)) (.s 10 30) (.g 8 30
  4)) (.g 4 43 4)) (.g 18 20 4)) (.g 10 41 4)) (.s 9 31) (.g 9 38 4)) (.g 20 31 4)) (.s 6 34) (.g
  4 34 4))

def tree10_86_58 : Tree :=
  .n 39 (.s 39 39) (.n 41 (.s 3 41) (.s 2 39) (.n 77 (.s 1 77) (.n 81 (.s 1 80) (.n 79 (.s 1 78)
  (.s 2 77) (.n 7 (.n 43 (.s 1 43) (.n 75 (.s 3 75) (.s 2 75) (.n 83 (.s 1 82) (.s 2 81) (.n 10
  (.s 3 7) (.n 47 (.s 3 44) (.n 5 (.n 74 (.n 37 (.s 7 37) (.s 2 37) (.n 14 (.s 7 7) (.n 73 (.s 1
  73) (.n 70 (.n 11 (.n 35 (.s 35 35) (.n 71 (.s 1 70) (.s 2 71) (.n 12 (.s 1 11) (.s 2 10) (.n 49
  (.s 5 44) (.s 2 47) (.n 30 (.s 30 44) (.s 10 30) (.n 21 (.n 23 (.s 21 23) (.n 13 (.n 17 (.n 66
  (.n 31 (.s 13 31) (.n 27 (.s 17 27) (.n 16 (.s 1 16) (.s 2 14) (.n 26 (.s 5 21) (.s 14 26) (.n
  62 (.n 63 (.s 1 62) (.s 10 63) (.n 33 (.s 11 33) (.s 2 31) (.n 18 (.s 1 17) (.n 69 (.s 1 69) (.n
  15 (.n 65 (.s 1 65) (.s 18 47) (.n 29 (.s 15 29) (.s 2 27) (.g 4 29 4))) (.s 15 69) (.g 15 16
  4)) (.g 4 33 4)) (.g 18 33 4)))) (.s 23 39) (.g 4 26 4)))) (.g 12 27 4)) (.g 8 31 4)) (.s 23 43)
  (.g 4 30 4)) (.s 6 17) (.g 17 30 4)) (.s 10 13) (.g 4 13 4)) (.g 20 23 4)) (.s 14 21) (.g 21 30
  4)))))) (.g 8 35 4)) (.s 11 73) (.g 4 11 8)) (.s 14 70) (.g 4 34 4)) (.g 4 37 4)) (.g 14 37 4)))
  (.s 10 74) (.g 4 38 4)) (.s 5 5) (.g 4 5 4)) (.g 4 47 4)) (.g 10 41 4)))) (.g 4 43 4)) (.s 7 77)
  (.g 7 8 8))) (.g 8 41 4)) (.g 4 41 4))) (.n 75 (.s 3 75) (.n 79 (.s 1 78) (.n 5 (.n 77 (.s 1 77)
  (.s 2 75) (.n 9 (.n 81 (.s 1 80) (.s 2 79) (.n 10 (.s 1 9) (.n 74 (.n 37 (.s 37 37) (.n 85 (.s 1
  85) (.s 6 79) (.n 14 (.s 5 9) (.n 70 (.n 73 (.s 1 73) (.s 2 73) (.n 12 (.s 3 9) (.s 2 10) (.n 35
  (.s 9 35) (.s 2 35) (.n 18 (.s 9 9) (.n 71 (.s 1 70) (.n 19 (.n 13 (.n 25 (.s 19 25) (.n 11 (.n
  15 (.n 29 (.s 15 29) (.n 30 (.s 11 19) (.s 10 30) (.n 23 (.n 22 (.s 1 22) (.s 18 22) (.n 31 (.s
  13 31) (.s 2 29) (.g 22 31 4))) (.s 2 23) (.g 23 30 4))) (.g 12 29 4)) (.s 10 15) (.g 15 34 4))
  (.s 11 14) (.g 11 34 4)) (.g 20 25 4)) (.s 13 71) (.g 4 13 8)) (.s 18 19) (.g 19 34 4)) (.g 4 35
  4)) (.g 18 35 4))))) (.s 14 70) (.g 4 34 4)) (.g 14 39 4))) (.g 8 37 4)) (.s 10 74) (.g 4 38 4))
  (.g 10 39 4))) (.s 9 75) (.g 4 9 8))) (.s 5 79) (.g 5 5 4)) (.g 8 39 4)) (.g 4 39 4))

def tree10_86_59 : Tree :=
  .n 84 (.n 38 (.n 76 (.s 38 38) (.n 78 (.n 82 tree10_86_55 (.s 6 76) (.g 8 42 4)) (.s 2 76) (.g 4
  42 4)) (.g 4 8 8)) (.s 2 38) (.n 12 (.n 72 (.s 12 72) (.n 74 (.n 78 (.n 66 (.s 12 66) (.s 6 66)
  (.n 5 (.n 17 (.s 5 12) (.n 11 (.s 1 11) (.s 6 11) (.n 79 (.s 1 78) (.n 81 (.s 1 80) (.s 2 79)
  (.g 11 38 4)) (.g 4 11 8))) (.g 17 17 4)) (.n 10 (.s 10 74) (.s 5 5) (.n 24 (.s 12 12) (.n 26
  (.n 48 (.s 26 48) (.s 24 24) (.g 8 8 4)) (.s 2 24) (.g 8 26 4)) (.g 10 24 4))) (.g 5 5 4))) (.s
  6 72) (.g 4 42 4)) (.s 2 72) (.g 4 38 4)) (.g 20 20 4)) (.s 6 6) (.n 83 (.s 1 83) (.n 77 (.s 3
  77) (.s 6 77) (.n 81 (.s 1 80) (.s 2 81) (.n 85 (.s 1 84) (.s 2 83) tree10_86_56))) (.n 41 (.n
  39 (.s 39 41) (.n 43 (.s 41 43) (.n 82 (.s 41 41) (.s 39 43) (.g 8 42 4)) (.g 8 43 4)) (.g 12 39
  4)) (.n 39 (.n 43 (.n 82 (.s 39 43) (.s 41 41) (.g 8 42 4)) (.s 2 41) (.g 8 43 4)) (.s 2 39) (.g
  12 39 4)) (.n 77 (.s 3 77) (.n 81 (.s 1 80) (.n 85 (.s 1 84) (.n 79 (.s 1 79) (.s 2 77)
  tree10_86_57) (.g 12 41 4)) (.g 8 41 4)) (.g 4 41 4)))))) (.n 44 (.n 78 (.n 82 (.n 34 (.s 34 44)
  (.s 6 34) (.n 86 (.n 38 (.s 38 44) (.s 2 38) tree10_86_58) (.s 2 84) (.g 20 34 4))) (.s 2 82)
  (.g 8 42 4)) (.s 6 78) (.g 4 42 4)) (.s 40 44) (.g 4 8 4)) (.n 12 (.n 9 (.s 3 9) (.n 7 (.n 5 (.s
  5 7) (.n 10 (.s 3 7) (.s 5 5) (.g 10 42 4)) (.g 5 5 4)) (.s 2 7) (.g 8 20 7)) (.g 4 8 9)) (.s 6
  6) (.g 8 12 8))

def tree10_86_60 : Tree :=
  .n 20 (.n 19 (.s 1 19) (.n 21 (.s 1 20) (.s 2 19) tree10_86_50) tree10_86_52) (.s 20 20) (.n 80
  (.n 42 (.n 38 (.s 38 42) (.s 2 38) tree10_86_54) (.s 2 40) (.n 6 (.n 5 (.s 1 5) (.n 3 (.s 3 3)
  (.s 2 3) (.n 7 (.s 1 6) (.s 2 5) (.g 3 7 4))) (.g 5 5 4)) (.n 8 (.n 72 (.s 8 72) (.n 78 (.n 70
  (.s 8 70) (.s 2 70) (.n 3 (.n 7 (.s 1 7) (.n 5 (.s 3 5) (.s 2 5) (.g 5 5 4)) (.g 7 7 7)) (.s 3
  3) (.g 4 42 3))) (.s 6 72) (.g 4 42 4)) (.g 20 20 4)) (.s 2 6) (.n 3 tree10_86_59 (.s 3 3) (.n
  38 (.n 76 (.s 38 38) (.n 36 (.n 74 (.s 36 38) (.s 2 74) (.g 8 42 3)) (.s 36 40) (.g 4 8 3)) (.g
  4 8 8)) (.s 2 38) (.g 3 3 4)))) (.g 4 6 4))) (.s 40 40) (.n 7 (.n 8 (.s 1 7) (.n 6 (.s 1 6) (.s
  2 6) (.n 16 (.n 42 (.n 26 (.s 16 26) (.n 58 (.s 16 42) (.n 28 (.n 56 (.s 28 28) (.s 2 56) (.g 4
  20 4)) (.s 2 26) (.g 20 28 4)) (.g 6 20 4)) (.g 6 26 6)) (.s 2 40) (.g 4 6 4)) (.s 8 8) (.g 16
  16 6))) (.g 8 8 8)) (.n 5 (.n 9 (.n 8 (.s 1 8) (.n 14 (.s 5 9) (.s 7 7) (.n 6 (.s 1 5) (.s 2 6)
  (.n 16 (.n 42 (.n 18 (.s 9 9) (.n 26 (.s 16 26) (.s 8 18) (.g 6 26 6)) (.g 14 18 6)) (.s 2 40)
  (.g 4 6 4)) (.s 8 8) (.g 16 16 6)))) (.g 8 8 8)) (.s 2 7) (.g 4 4 9)) (.s 2 5) (.g 20 20 5)) (.g
  4 20 7)))

def tree10_86_61 : Tree :=
  .n 32 (.n 16 (.s 16 16) (.n 5 (.n 10 (.s 5 5) (.n 37 (.s 5 32) (.n 27 (.s 5 27) (.s 10 27) (.n
  18 (.n 39 (.n 36 (.s 18 18) (.n 34 (.s 5 34) (.s 2 34) (.g 1 1 4)) (.g 1 27 1)) (.s 2 37) (.g 4
  27 1)) (.s 2 16) (.g 1 18 1))) (.g 1 4 4)) (.g 1 1 1)) (.n 10 (.n 20 (.s 10 10) (.s 20 20) (.n 8
  (.n 56 (.n 48 (.s 8 48) (.n 42 (.s 10 32) (.s 2 40) (.n 14 (.n 6 (.s 6 8) (.n 54 (.n 18 (.s 8
  10) (.s 2 16) (.n 46 (.s 8 46) (.s 2 46) (.g 18 20 1))) (.s 6 48) (.g 4 42 1)) (.g 6 6 1)) (.s 2
  14) (.g 14 20 1))) (.g 20 20 1)) (.s 16 40) (.g 4 20 4)) (.s 8 8) (.g 4 8 1))) (.s 5 5) (.g 1 1
  1)) (.n 14 (.n 18 (.s 14 18) (.s 2 16) (.g 5 5 1)) (.s 2 14) (.g 1 5 1))) (.g 4 4 1)) (.n 16 (.n
  34 (.n 8 (.s 8 8) (.s 8 32) (.n 20 (.n 72 (.n 10 (.s 10 10) (.n 38 (.s 34 38) (.s 2 38) (.n 50
  (.s 16 34) (.s 10 40) (.g 4 38 1))) (.g 1 1 1)) (.s 32 40) (.g 4 4 8)) (.s 20 20) (.g 4 8 1)))
  (.s 2 32) (.g 1 1 4)) (.s 16 16) (.g 4 4 1)) (.n 20 (.n 10 (.s 10 10) (.n 12 (.n 8 (.s 8 12) (.s
  2 8) (.n 80 (.n 24 (.s 12 12) (.n 68 (.s 12 68) (.n 16 (.n 48 (.n 28 (.s 12 16) (.s 28 40) (.n
  64 (.s 16 48) (.s 24 40) (.g 28 28 1))) (.s 24 24) (.g 8 32 1)) (.s 16 24) (.g 4 4 1)) (.g 4 32
  4)) (.g 8 8 1)) (.s 40 40) (.g 8 8 8))) (.s 2 10) (.g 12 12 1)) (.g 1 1 1)) (.s 20 20) (.g 4 20
  1))

def tree10_86_62 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 7 (.n 15 (.s 5 15) (.s 3 12) (.n 13 (.s 6 7) (.s 3 10)
  (.n 1 (.s 1 5) (.n 44 (.s 6 44) (.n 43 (.s 7 43) (.s 1 43) (.n 25 (.s 5 20) (.n 11 (.s 5 6) (.s
  1 10) (.n 45 (.s 5 45) (.s 1 44) (.n 4 (.n 16 (.s 4 16) (.n 26 (.s 6 20) (.s 1 25) (.n 8 (.s 4
  4) (.s 8 8) (.g 2 8 2))) (.g 11 16 2)) (.s 1 3) (.g 2 11 4)))) (.g 2 25 2))) (.g 13 15 2)) (.g 1
  13 2)))) (.s 3 7) (.g 7 7 2)) (.g 2 12 2)) (.g 3 3 3)) (.n 3 (.n 12 (.n 7 (.s 5 7) (.n 47 (.s 3
  47) (.s 7 40) (.n 1 (.n 4 (.s 1 3) (.s 4 6) (.n 13 (.s 1 12) (.s 6 7) (.g 2 13 4))) (.s 1 6) (.g
  1 30 2))) (.g 7 7 2)) (.s 6 6) (.g 2 12 2)) (.s 3 3) (.g 3 3 3)) (.n 80 (.n 60 (.s 20 60) (.n 70
  (.s 20 50) (.s 10 60) (.n 3 (.n 8 (.s 3 5) (.n 16 (.n 48 (.n 11 (.s 5 11) (.n 24 (.s 24 24) (.n
  12 (.n 4 (.s 4 12) (.s 4 4) (.n 19 (.s 3 16) (.s 8 11) (.g 19 19 4))) (.s 12 12) (.g 2 12 2))
  (.g 2 6 2)) (.g 11 11 6)) (.s 8 40) (.g 2 30 2)) (.s 8 8) (.g 6 16 6)) (.g 6 8 2)) (.n 7 (.n 12
  (.s 5 7) (.n 27 (.s 7 20) (.n 24 (.n 48 (.s 24 24) (.s 12 48) (.g 2 30 2)) (.s 3 24) (.g 2 6 2))
  (.g 27 27 2)) (.g 2 12 2)) (.s 3 7) (.g 7 7 2)) (.g 3 3 3))) (.g 6 6 6)) (.s 40 40) (.g 2 30 6))

def tree10_86_63 : Tree :=
  .n 7 (.n 4 (.n 1 (.s 1 4) (.n 9 (.s 4 5) (.s 1 9) (.n 27 (.s 7 20) (.n 17 (.n 34 (.s 17 17) (.n
  68 (.n 75 (.s 7 68) (.n 11 (.s 4 7) (.s 1 10) (.n 85 (.s 17 68) (.s 10 75) (.g 2 11 9))) (.g 9
  50 2)) (.s 34 34) (.g 2 50 2)) (.g 9 9 2)) (.s 10 17) (.g 17 17 2)) (.g 2 9 2))) (.n 11 (.s 4 7)
  (.n 12 (.s 5 7) (.n 6 (.n 24 (.s 4 20) (.s 12 12) (.n 3 (.s 3 3) (.n 8 (.s 4 4) (.s 3 8) (.g 8 8
  1)) (.g 2 24 3))) (.s 6 6) (.g 1 1 6)) (.g 2 2 1)) (.g 1 2 1))) (.n 14 (.s 7 7) (.s 4 10) (.n 44
  (.n 80 (.n 36 (.s 36 44) (.s 4 36) (.n 6 (.n 1 (.s 1 5) (.n 3 (.s 3 3) (.s 1 3) (.n 12 (.s 5 7)
  (.n 13 (.s 6 7) (.s 1 12) (.g 13 13 3)) (.g 12 14 3))) (.g 14 14 1)) (.s 4 6) (.g 6 14 2))) (.s
  40 40) (.g 14 50 2)) (.s 4 40) (.g 14 14 2))) (.n 30 (.n 14 (.s 7 7) (.n 24 (.n 17 (.s 7 17) (.n
  54 (.s 24 30) (.s 14 40) (.n 6 (.s 6 24) (.n 19 (.s 5 19) (.n 11 (.n 9 (.s 9 11) (.s 9 10) (.g 9
  9 4)) (.s 6 11) (.g 11 11 4)) (.g 19 19 2)) (.g 2 4 6))) (.g 17 17 2)) (.s 10 14) (.g 4 4 2))
  (.g 4 14 4)) (.s 10 30) (.g 4 30 2))) (.n 17 (.n 3 (.s 3 17) (.s 3 7) (.n 30 (.n 22 (.s 5 17)
  (.n 13 (.s 13 17) (.n 29 (.n 23 (.n 24 (.s 5 24) (.n 28 (.s 5 23) (.n 21 (.n 47 (.s 17 30) (.s 7
  40) (.n 12 (.s 5 12) (.s 10 12) (.n 4 (.s 4 17) (.s 4 24) (.g 3 12 4)))) (.s 7 21) (.g 2 3 2))
  (.g 2 2 3)) (.g 2 24 3)) (.s 10 13) (.g 3 23 3)) (.s 7 22) (.g 2 3 3)) (.g 13 13 3)) (.g 3 3 2))
  (.s 10 30) (.g 3 3 3))) (.s 7 10) (.g 17 17 2)) (.n 30 (.n 25 (.s 5 20) (.n 60 (.s 30 30) (.n 65
  (.n 70 (.s 5 65) (.s 10 60) (.g 7 7 7)) (.s 25 40) (.g 2 7 7)) (.g 2 2 7)) (.g 2 7 2)) (.s 10
  30) (.g 7 7 2))

def tree10_86_64 : Tree :=
  .n 8 (.n 4 (.s 4 4) (.n 12 (.s 8 12) (.n 14 (.s 8 14) (.s 4 10) (.n 44 (.s 22 22) (.n 32 (.n 16
  (.s 8 8) (.s 4 12) (.n 34 (.n 24 (.s 8 24) (.s 12 12) (.n 54 (.s 20 34) (.s 10 44) (.g 14 24
  2))) (.s 10 34) (.g 2 16 2))) (.s 12 32) (.g 2 14 2)) (.g 14 14 2))) (.g 12 12 2)) (.g 4 4 4))
  (.n 4 (.n 16 (.s 4 16) (.s 8 8) (.n 18 (.s 4 18) (.s 8 10) (.n 3 (.n 1 (.s 1 3) (.n 6 (.s 3 3)
  (.n 12 (.n 34 (.s 12 22) (.n 7 (.s 3 4) (.s 1 6) (.n 17 (.s 3 17) (.s 17 17) (.g 7 17 2))) (.g 2
  16 2)) (.s 6 6) (.g 12 12 2)) (.g 6 18 2)) (.g 16 16 1)) (.n 6 (.n 12 (.s 6 6) (.n 11 (.s 11 11)
  (.s 3 8) (.n 24 (.s 4 20) (.s 12 12) (.n 42 (.s 20 22) (.n 34 (.n 52 (.n 38 (.s 4 34) (.n 48 (.s
  4 48) (.s 10 38) (.g 16 16 2)) (.g 11 11 2)) (.s 10 42) (.g 18 18 2)) (.s 8 34) (.g 2 16 2)) (.g
  2 24 2)))) (.g 12 12 2)) (.s 3 3) (.g 6 18 2)) (.n 42 (.s 20 22) (.n 21 (.n 1 (.s 1 20) (.n 43
  (.s 21 22) (.s 1 42) (.g 3 16 3)) (.g 16 16 1)) (.s 21 21) (.g 2 3 2)) (.g 2 16 3))))) (.s 4 4)
  (.g 4 4 4)) (.n 13 (.n 26 (.s 13 13) (.n 16 (.n 3 (.s 3 13) (.n 4 (.s 4 16) (.n 32 (.s 16 16)
  (.n 64 (.n 80 (.s 16 64) (.n 36 (.s 16 20) (.s 4 32) (.n 54 (.n 6 (.s 6 16) (.s 3 3) (.n 76 (.s
  22 54) (.s 4 76) (.g 6 6 8))) (.s 26 54) (.g 2 36 2))) (.g 8 8 8)) (.s 32 32) (.g 8 40 2)) (.g 8
  8 2)) (.g 4 4 4)) (.g 8 8 3)) (.s 10 16) (.g 8 16 2)) (.g 2 8 2)) (.n 3 (.n 26 (.n 4 (.s 4 22)
  (.n 6 (.s 3 3) (.s 4 6) (.n 52 (.s 26 26) (.n 56 (.n 28 (.s 28 28) (.n 78 (.s 22 56) (.n 18 (.n
  74 (.s 18 56) (.s 4 74) (.g 2 8 8)) (.s 10 18) (.g 6 18 2)) (.g 6 8 8)) (.g 6 6 2)) (.s 4 52)
  (.g 2 6 6)) (.g 2 2 6))) (.g 4 4 4)) (.s 13 13) (.g 2 8 2)) (.s 3 10) (.g 8 8 3)) (.n 42 (.s 20
  22) (.n 32 (.n 12 (.s 12 20) (.n 16 (.s 16 16) (.n 4 (.n 26 (.s 4 22) (.s 10 16) (.g 2 8 2)) (.s
  4 12) (.g 4 4 4)) (.g 8 16 2)) (.g 12 12 2)) (.s 10 32) (.g 8 8 2)) (.g 13 13 2)))

def tree10_86_65 : Tree :=
  .n 16 (.n 36 (.s 16 20) (.n 4 (.s 4 16) (.s 4 36) (.n 44 (.s 16 28) (.n 84 (.n 8 (.s 8 8) (.s 8
  36) (.n 32 (.s 16 16) (.n 68 (.s 16 68) (.s 32 36) (.g 2 2 8)) (.g 8 8 2))) (.s 40 44) (.g 2 2
  10)) (.g 2 10 4))) (.g 10 10 2)) (.s 16 40) (.n 48 (.s 20 28) (.n 8 (.s 8 20) (.s 8 40) (.n 80
  (.n 4 (.n 32 (.s 4 28) (.n 76 (.s 4 76) (.n 36 (.n 24 (.s 4 20) (.s 24 24) (.n 64 (.s 28 36) (.s
  32 32) (.g 24 24 2))) (.s 36 40) (.g 10 10 2)) (.g 2 10 8)) (.g 8 8 2)) (.n 36 (.n 52 (.s 28 52)
  (.s 4 48) (.n 18 (.s 18 18) (.n 74 (.n 6 (.s 6 74) (.n 34 (.n 42 (.n 70 (.s 28 42) (.n 76 (.s 34
  42) (.s 6 70) (.g 8 52 2)) (.g 2 52 2)) (.s 6 42) (.g 10 16 2)) (.s 6 34) (.g 2 16 2)) (.g 2 2
  6)) (.s 18 56) (.g 2 8 8)) (.g 18 18 2))) (.s 4 36) (.g 10 10 2)) (.n 24 (.n 52 (.s 24 28) (.n
  44 (.s 20 24) (.n 26 (.n 22 (.n 46 (.s 20 26) (.n 42 (.s 20 22) (.n 58 (.s 22 58) (.n 82 (.n 12
  (.s 12 12) (.s 12 40) (.n 6 (.s 6 20) (.s 6 40) (.n 1 (.n 21 (.s 1 20) (.s 21 21) (.n 41 (.s 41
  41) (.n 81 (.s 1 80) (.s 40 41) (.g 12 21 6)) (.g 4 21 2))) (.n 41 (.s 41 41) (.s 1 40) (.n 21
  (.n 59 (.s 21 59) (.s 1 58) (.g 2 41 2)) (.s 21 21) (.g 4 21 2))) (.g 1 1 1)))) (.s 40 42) (.g 2
  16 8)) (.g 10 16 4)) (.g 10 16 2)) (.g 4 10 4)) (.s 22 22) (.g 2 4 2)) (.s 26 26) (.g 2 8 2))
  (.g 2 10 4)) (.g 4 16 4)) (.s 24 24) (.g 4 4 2))) (.s 40 40) (.g 8 8 8))) (.g 16 16 2))

def tree10_86_66 : Tree :=
  .n 8 (.n 28 (.s 8 20) (.n 12 (.s 8 12) (.s 12 28) (.n 4 (.s 4 4) (.n 36 (.n 44 (.s 8 36) (.s 4
  40) (.n 14 (.n 6 (.s 6 8) (.n 3 (.n 5 (.s 3 5) (.n 1 (.n 34 (.s 14 20) (.s 6 28) (.n 9 (.s 1 8)
  (.s 4 5) (.g 9 9 2))) (.s 1 4) (.g 1 1 1)) (.g 2 2 5)) (.s 3 3) (.g 10 10 3)) (.g 2 6 6)) (.s 14
  14) (.g 14 14 2))) (.s 4 36) (.g 10 10 2)) (.g 12 12 4))) (.g 2 10 2)) (.n 12 (.n 6 (.s 6 6) (.n
  32 (.s 12 20) (.s 8 32) (.n 14 (.n 28 (.s 14 14) (.n 36 (.n 50 (.s 14 36) (.n 58 (.n 38 (.s 20
  38) (.n 30 (.n 34 (.s 14 20) (.s 6 28) (.n 16 (.s 14 16) (.s 8 8) (.g 2 16 2))) (.s 8 30) (.g 10
  30 2)) (.g 2 38 2)) (.s 8 50) (.g 10 32 2)) (.g 2 32 2)) (.s 8 28) (.g 10 10 2)) (.g 2 10 2))
  (.s 6 8) (.g 2 14 2))) (.g 2 6 6)) (.n 6 (.n 28 (.n 48 (.s 20 28) (.s 8 40) (.n 16 (.n 22 (.s 6
  16) (.n 4 (.s 4 16) (.s 4 4) (.n 14 (.s 6 14) (.s 8 14) (.g 2 14 4))) (.g 10 22 2)) (.s 8 8) (.g
  16 16 2))) (.s 12 28) (.g 2 10 2)) (.s 6 6) (.g 2 6 6)) (.n 4 (.n 16 (.s 4 16) (.s 8 8) (.n 48
  (.n 28 (.s 20 28) (.n 44 (.s 4 44) (.n 36 (.n 84 (.s 36 48) (.s 40 44) (.g 12 56 2)) (.s 8 28)
  (.g 10 10 2)) (.g 12 16 2)) (.g 2 10 2)) (.s 8 40) (.g 16 16 2))) (.s 4 4) (.g 12 12 4))) (.n 80
  (.n 6 (.n 74 (.s 6 74) (.n 34 (.n 28 (.s 6 28) (.n 68 (.s 34 34) (.s 28 40) (.g 2 2 8)) (.g 2 10
  2)) (.s 34 40) (.g 8 10 2)) (.g 2 56 2)) (.n 34 (.n 68 (.s 34 34) (.n 28 (.n 74 (.n 46 (.s 28
  46) (.s 6 40) (.n 62 (.s 28 34) (.s 6 62) (.n 3 (.n 23 (.s 3 20) (.n 17 (.s 3 17) (.s 6 17) (.n
  29 (.n 1 (.s 1 28) (.n 5 (.s 5 29) (.s 1 5) (.g 5 17 5)) (.g 1 1 1)) (.s 6 23) (.g 17 29 2)))
  (.g 23 23 2)) (.s 3 3) (.n 12 (.n 16 (.s 12 16) (.n 22 (.s 12 22) (.s 6 16) (.g 3 3 2)) (.g 16
  16 3)) (.s 6 6) (.g 10 12 3))))) (.s 6 68) (.g 2 56 2)) (.s 28 40) (.g 2 10 2)) (.g 2 2 8)) (.s
  6 34) (.g 8 10 2)) (.g 2 6 6)) (.s 40 40) (.g 8 56 2))

def tree10_86_67 : Tree :=
  .n 40 (.s 20 20) (.n 56 (.n 28 (.s 28 28) (.n 36 (.s 20 36) (.n 76 (.s 20 56) (.s 36 40) (.n 8
  (.n 4 (.s 4 4) (.s 4 36) (.n 12 (.s 8 12) (.s 12 28) (.n 48 (.s 8 48) (.n 24 (.n 32 (.s 8 24)
  (.n 64 (.s 8 56) (.s 28 36) (.n 16 (.s 8 8) (.s 16 16) (.g 16 16 4))) (.g 4 12 2)) (.s 24 24)
  (.g 4 4 2)) (.g 12 48 2)))) (.s 8 28) (.g 2 10 8))) (.g 10 10 2)) (.g 2 10 2)) (.n 28
  tree10_86_65 (.s 28 28) (.g 2 10 2)) tree10_86_66) (.n 8 (.n 4 (.s 4 4) (.n 12 (.s 8 12) (.n 28
  (.s 8 20) (.n 14 (.n 22 (.s 8 14) (.n 16 (.s 8 8) (.s 4 12) (.n 34 (.s 14 20) (.s 12 22) (.g 2
  16 2))) (.g 2 22 2)) (.s 14 14) (.g 10 14 2)) (.g 2 10 2)) (.g 12 12 2)) (.g 4 4 4)) (.n 4 (.n
  16 (.s 4 16) (.s 8 8) (.n 6 (.n 14 (.s 6 14) (.n 22 (.n 28 (.s 6 22) (.s 14 14) (.g 2 10 2)) (.s
  8 14) (.g 2 22 2)) (.g 10 14 2)) (.n 14 (.n 28 (.s 14 14) (.n 34 (.s 14 20) (.s 6 28) (.g 2 16
  2)) (.g 2 10 2)) (.s 6 8) (.g 10 14 2)) (.n 24 (.s 4 20) (.n 12 (.n 32 (.s 12 20) (.s 8 24) (.g
  6 10 2)) (.s 12 12) (.g 12 12 2)) (.g 2 6 2)))) (.s 4 4) (.g 4 4 4)) (.n 16 (.n 4 (.s 4 16) (.n
  32 (.s 16 16) (.n 36 (.s 16 20) (.s 4 32) (.g 10 10 2)) (.g 8 8 2)) (.g 4 4 4)) (.n 32 (.n 12
  (.s 12 20) (.n 4 (.n 28 (.s 4 28) (.s 12 16) (.g 2 10 2)) (.s 4 12) (.g 4 4 4)) (.g 12 12 2))
  (.s 16 16) (.g 8 8 2)) (.g 8 16 2)))

def tree10_86_68 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 7 (.n 47 (.s 7 40) (.s 3 47) (.n 1 (.s 1 6) (.n 4 (.s 4
  6) (.s 1 3) (.n 13 (.s 6 7) (.s 1 12) (.g 2 13 4))) (.g 1 30 2))) (.s 5 7) (.g 7 7 2)) (.g 2 12
  2)) (.g 3 3 3)) (.n 3 (.n 12 (.n 7 (.s 3 7) (.n 15 (.s 3 12) (.s 5 15) (.n 13 (.s 3 10) (.s 6 7)
  (.n 1 (.n 44 (.n 43 (.s 1 43) (.s 7 43) (.n 25 (.n 11 (.s 1 10) (.s 5 6) (.n 45 (.s 1 44) (.s 5
  45) (.n 4 (.s 1 3) (.n 16 (.n 26 (.s 1 25) (.s 6 20) (.n 8 (.s 8 8) (.s 4 4) (.g 2 8 2))) (.s 4
  16) (.g 11 16 2)) (.g 2 11 4)))) (.s 5 20) (.g 2 25 2))) (.s 6 44) (.g 13 15 2)) (.s 1 5) (.g 1
  13 2)))) (.g 7 7 2)) (.s 6 6) (.g 2 12 2)) (.s 3 3) (.g 3 3 3)) (.n 80 (.s 40 40) (.n 60 (.n 70
  (.s 10 60) (.s 20 50) (.n 3 (.n 7 (.s 3 7) (.n 12 (.n 27 (.n 24 (.s 3 24) (.n 48 (.s 12 48) (.s
  24 24) (.g 2 30 2)) (.g 2 6 2)) (.s 7 20) (.g 27 27 2)) (.s 5 7) (.g 2 12 2)) (.g 7 7 2)) (.n 8
  (.n 16 (.s 8 8) (.n 48 (.s 8 40) (.n 11 (.n 24 (.n 12 (.s 12 12) (.n 4 (.s 4 4) (.s 4 12) (.n 19
  (.s 8 11) (.s 3 16) (.g 19 19 4))) (.g 2 12 2)) (.s 24 24) (.g 2 6 2)) (.s 5 11) (.g 11 11 6))
  (.g 2 30 2)) (.g 6 16 6)) (.s 3 5) (.g 6 8 2)) (.g 3 3 3))) (.s 20 60) (.g 6 6 6)) (.g 2 30 6))

def tree10_86_69 : Tree :=
  .n 7 (.n 17 (.s 7 10) (.n 3 (.s 3 7) (.s 3 17) (.n 22 (.n 29 (.s 7 22) (.n 24 (.n 31 (.s 7 24)
  (.n 12 (.s 10 12) (.s 5 12) (.n 14 (.s 7 7) (.s 14 17) (.g 12 14 3))) (.g 3 31 2)) (.s 5 24) (.g
  2 24 3)) (.g 2 3 3)) (.s 5 17) (.g 3 3 2))) (.g 17 17 2)) (.n 4 (.n 14 (.s 4 10) (.s 7 7) (.n 44
  (.s 4 40) (.n 80 (.s 40 40) (.n 36 (.s 4 36) (.s 36 44) (.n 6 (.s 4 6) (.n 1 (.n 3 (.s 1 3) (.s
  3 3) (.n 12 (.n 13 (.s 1 12) (.s 6 7) (.g 13 13 3)) (.s 5 7) (.g 12 14 3))) (.s 1 5) (.g 14 14
  1)) (.g 6 14 2))) (.g 14 50 2)) (.g 14 14 2))) (.n 1 (.n 9 (.s 1 9) (.s 4 5) (.n 27 (.n 17 (.s
  10 17) (.n 34 (.n 68 (.s 34 34) (.n 75 (.n 11 (.s 1 10) (.s 4 7) (.n 85 (.s 10 75) (.s 17 68)
  (.g 2 11 9))) (.s 7 68) (.g 9 50 2)) (.g 2 50 2)) (.s 17 17) (.g 9 9 2)) (.g 17 17 2)) (.s 7 20)
  (.g 2 9 2))) (.s 1 4) (.n 11 (.n 12 (.n 6 (.s 6 6) (.n 24 (.s 12 12) (.s 4 20) (.n 3 (.n 8 (.s 3
  8) (.s 4 4) (.g 8 8 1)) (.s 3 3) (.g 2 24 3))) (.g 1 1 6)) (.s 5 7) (.g 2 2 1)) (.s 4 7) (.g 1 2
  1))) (.n 14 (.n 30 (.s 10 30) (.n 24 (.s 10 14) (.n 17 (.n 54 (.s 14 40) (.s 24 30) (.n 6 (.n 19
  (.n 11 (.s 6 11) (.n 9 (.s 9 10) (.s 9 11) (.g 9 9 4)) (.g 11 11 4)) (.s 5 19) (.g 19 19 2)) (.s
  6 24) (.g 2 4 6))) (.s 7 17) (.g 17 17 2)) (.g 4 4 2)) (.g 4 30 2)) (.s 7 7) (.g 4 14 4))) (.n
  25 (.n 65 (.s 25 40) (.n 60 (.n 70 (.s 10 60) (.s 5 65) (.g 7 7 7)) (.s 5 60) (.g 2 2 7)) (.g 2
  7 7)) (.s 5 20) (.g 2 7 2))

def tree10_86_70 : Tree :=
  .n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4 16) (.n 18 (.s 8 10) (.s 4 18) (.n 3 (.n 6 (.s 3 3)
  (.n 12 (.n 11 (.s 3 8) (.s 11 11) (.n 24 (.s 12 12) (.s 4 20) (.n 42 (.n 34 (.s 8 34) (.n 52 (.s
  10 42) (.n 38 (.n 48 (.s 10 38) (.s 4 48) (.g 16 16 2)) (.s 4 34) (.g 11 11 2)) (.g 18 18 2))
  (.g 2 16 2)) (.s 20 22) (.g 2 24 2)))) (.s 6 6) (.g 12 12 2)) (.g 6 18 2)) (.n 1 (.n 6 (.n 12
  (.s 6 6) (.n 34 (.n 7 (.s 1 6) (.s 3 4) (.n 17 (.s 17 17) (.s 3 17) (.g 7 17 2))) (.s 12 22) (.g
  2 16 2)) (.g 12 12 2)) (.s 3 3) (.g 6 18 2)) (.s 1 3) (.g 16 16 1)) (.n 42 (.n 21 (.s 21 21) (.n
  1 (.n 43 (.s 1 42) (.s 21 22) (.g 3 16 3)) (.s 1 20) (.g 16 16 1)) (.g 2 3 2)) (.s 20 22) (.g 2
  16 3))))) (.g 4 4 4)) (.n 4 (.n 12 (.n 14 (.s 4 10) (.s 8 14) (.n 44 (.n 32 (.s 12 32) (.n 16
  (.s 4 12) (.s 8 8) (.n 34 (.s 10 34) (.n 24 (.s 12 12) (.s 8 24) (.n 54 (.s 10 44) (.s 20 34)
  (.g 14 24 2))) (.g 2 16 2))) (.g 2 14 2)) (.s 22 22) (.g 14 14 2))) (.s 8 12) (.g 12 12 2)) (.s
  4 4) (.g 4 4 4)) (.n 13 (.n 3 (.s 3 10) (.n 26 (.s 13 13) (.n 4 (.n 6 (.s 4 6) (.s 3 3) (.n 52
  (.n 56 (.s 4 52) (.n 28 (.n 78 (.n 18 (.s 10 18) (.n 74 (.s 4 74) (.s 18 56) (.g 2 8 8)) (.g 6
  18 2)) (.s 22 56) (.g 6 8 8)) (.s 28 28) (.g 6 6 2)) (.g 2 6 6)) (.s 26 26) (.g 2 2 6))) (.s 4
  22) (.g 4 4 4)) (.g 2 8 2)) (.g 8 8 3)) (.n 26 (.n 16 (.s 10 16) (.n 3 (.n 4 (.n 32 (.n 64 (.s
  32 32) (.n 80 (.n 36 (.s 4 32) (.s 16 20) (.n 54 (.s 26 54) (.n 6 (.s 3 3) (.s 6 16) (.n 76 (.s
  4 76) (.s 22 54) (.g 6 6 8))) (.g 2 36 2))) (.s 16 64) (.g 8 8 8)) (.g 8 40 2)) (.s 16 16) (.g 8
  8 2)) (.s 4 16) (.g 4 4 4)) (.s 3 13) (.g 8 8 3)) (.g 8 16 2)) (.s 13 13) (.g 2 8 2)) (.n 42 (.n
  32 (.s 10 32) (.n 12 (.n 16 (.n 4 (.s 4 12) (.n 26 (.s 10 16) (.s 4 22) (.g 2 8 2)) (.g 4 4 4))
  (.s 16 16) (.g 8 16 2)) (.s 12 20) (.g 12 12 2)) (.g 8 8 2)) (.s 20 22) (.g 13 13 2)))

def tree10_86_71 : Tree :=
  .n 16 (.s 16 40) (.n 36 (.n 4 (.s 4 36) (.s 4 16) (.n 44 (.n 84 (.s 40 44) (.n 8 (.s 8 36) (.s 8
  8) (.n 32 (.n 68 (.s 32 36) (.s 16 68) (.g 2 2 8)) (.s 16 16) (.g 8 8 2))) (.g 2 2 10)) (.s 16
  28) (.g 2 10 4))) (.s 16 20) (.g 10 10 2)) (.n 48 (.n 8 (.s 8 40) (.s 8 20) (.n 80 (.s 40 40)
  (.n 4 (.n 36 (.s 4 36) (.n 52 (.s 4 48) (.s 28 52) (.n 18 (.n 74 (.s 18 56) (.n 6 (.n 34 (.s 6
  34) (.n 42 (.s 6 42) (.n 70 (.n 76 (.s 6 70) (.s 34 42) (.g 8 52 2)) (.s 28 42) (.g 2 52 2)) (.g
  10 16 2)) (.g 2 16 2)) (.s 6 74) (.g 2 2 6)) (.g 2 8 8)) (.s 18 18) (.g 18 18 2))) (.g 10 10 2))
  (.n 32 (.n 76 (.n 36 (.s 36 40) (.n 24 (.s 24 24) (.s 4 20) (.n 64 (.s 32 32) (.s 28 36) (.g 24
  24 2))) (.g 10 10 2)) (.s 4 76) (.g 2 10 8)) (.s 4 28) (.g 8 8 2)) (.n 52 (.n 24 (.s 24 24) (.n
  26 (.s 26 26) (.n 44 (.n 46 (.n 22 (.s 22 22) (.n 42 (.n 58 (.n 82 (.s 40 42) (.n 12 (.s 12 40)
  (.s 12 12) (.n 6 (.s 6 40) (.s 6 20) (.n 1 (.n 41 (.s 1 40) (.s 41 41) (.n 21 (.s 21 21) (.n 59
  (.s 1 58) (.s 21 59) (.g 2 41 2)) (.g 4 21 2))) (.n 21 (.s 21 21) (.s 1 20) (.n 41 (.n 81 (.s 40
  41) (.s 1 80) (.g 12 21 6)) (.s 41 41) (.g 4 21 2))) (.g 1 1 1)))) (.g 2 16 8)) (.s 22 58) (.g
  10 16 4)) (.s 20 22) (.g 10 16 2)) (.g 2 4 2)) (.s 20 26) (.g 4 10 4)) (.s 20 24) (.g 2 10 4))
  (.g 2 8 2)) (.g 4 4 2)) (.s 28 52) (.g 4 16 4))) (.g 8 8 8))) (.s 20 28) (.g 16 16 2))

def tree10_86_72 : Tree :=
  .n 8 (.n 12 (.n 6 (.s 6 6) (.n 28 (.s 12 28) (.n 48 (.s 8 40) (.s 20 28) (.n 22 (.n 16 (.s 8 8)
  (.n 14 (.s 8 14) (.s 6 14) (.n 4 (.s 4 4) (.s 4 16) (.g 2 14 4))) (.g 16 16 2)) (.s 6 22) (.g 10
  22 2))) (.g 2 10 2)) (.g 2 6 6)) (.n 6 (.n 32 (.s 8 32) (.s 12 20) (.n 14 (.s 6 8) (.n 28 (.n 36
  (.s 8 28) (.n 50 (.n 58 (.s 8 50) (.n 38 (.n 30 (.s 8 30) (.n 34 (.s 6 28) (.s 14 20) (.n 16 (.s
  8 8) (.s 14 16) (.g 2 16 2))) (.g 10 30 2)) (.s 20 38) (.g 2 38 2)) (.g 10 32 2)) (.s 14 36) (.g
  2 32 2)) (.g 10 10 2)) (.s 14 14) (.g 2 10 2)) (.g 2 14 2))) (.s 6 6) (.g 2 6 6)) (.n 4 (.s 4 4)
  (.n 16 (.s 8 8) (.s 4 16) (.n 48 (.s 8 40) (.n 28 (.n 44 (.n 36 (.s 8 28) (.n 84 (.s 40 44) (.s
  36 48) (.g 12 56 2)) (.g 10 10 2)) (.s 4 44) (.g 12 16 2)) (.s 20 28) (.g 2 10 2)) (.g 16 16
  2))) (.g 12 12 4))) (.n 28 (.n 12 (.s 12 28) (.s 8 12) (.n 4 (.n 36 (.s 4 36) (.n 44 (.s 4 40)
  (.s 8 36) (.n 18 (.n 14 (.s 4 14) (.n 6 (.n 3 (.s 3 3) (.n 5 (.n 1 (.s 1 4) (.n 34 (.s 6 28) (.s
  14 20) (.n 9 (.s 4 5) (.s 1 8) (.g 9 9 2))) (.g 1 1 1)) (.s 3 5) (.g 2 2 5)) (.g 10 10 3)) (.s 6
  8) (.g 2 6 6)) (.g 14 14 2)) (.s 18 18) (.g 10 18 2))) (.g 10 10 2)) (.s 4 4) (.g 12 12 4))) (.s
  8 20) (.g 2 10 2)) (.n 80 (.s 40 40) (.n 6 (.n 34 (.s 6 34) (.n 68 (.n 28 (.s 28 40) (.n 74 (.s
  6 68) (.n 46 (.s 6 40) (.s 28 46) (.n 62 (.s 6 62) (.s 28 34) (.n 3 (.s 3 3) (.n 23 (.n 17 (.s 6
  17) (.s 3 17) (.n 83 (.n 15 (.s 15 68) (.n 43 (.s 40 43) (.s 15 28) (.g 10 17 2)) (.g 15 15 2))
  (.s 3 80) (.g 2 17 8))) (.s 3 20) (.g 23 23 2)) (.n 14 (.n 37 (.n 23 (.s 14 23) (.n 43 (.s 6 37)
  (.s 20 23) (.g 3 43 2)) (.g 23 23 2)) (.s 37 37) (.g 3 37 2)) (.s 14 14) (.g 8 14 3))))) (.g 2
  56 2)) (.g 2 10 2)) (.s 34 34) (.g 2 2 8)) (.g 8 10 2)) (.n 74 (.n 34 (.s 34 40) (.n 28 (.n 68
  (.s 28 40) (.s 34 34) (.g 2 2 8)) (.s 6 28) (.g 2 10 2)) (.g 8 10 2)) (.s 6 74) (.g 2 56 2)) (.g
  2 6 6)) (.g 8 56 2))

def tree10_86_73 : Tree :=
  .n 40 (.n 56 (.n 28 (.s 28 28) tree10_86_71 (.g 2 10 2)) (.n 28 (.n 36 (.n 76 (.s 36 40) (.s 20
  56) (.n 8 (.s 8 28) (.n 4 (.s 4 36) (.s 4 4) (.n 12 (.s 12 28) (.s 8 12) (.n 48 (.n 24 (.s 24
  24) (.n 32 (.n 64 (.s 28 36) (.s 8 56) (.n 16 (.s 16 16) (.s 8 8) (.g 16 16 4))) (.s 8 24) (.g 4
  12 2)) (.g 4 4 2)) (.s 8 48) (.g 12 48 2)))) (.g 2 10 8))) (.s 20 36) (.g 10 10 2)) (.s 28 28)
  (.g 2 10 2)) tree10_86_72) (.s 20 20) (.n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4 16) (.n 6 (.n
  14 (.s 6 8) (.n 28 (.n 34 (.s 6 28) (.s 14 20) (.g 2 16 2)) (.s 14 14) (.g 2 10 2)) (.g 10 14
  2)) (.n 14 (.n 22 (.s 8 14) (.n 28 (.s 14 14) (.s 6 22) (.g 2 10 2)) (.g 2 22 2)) (.s 6 14) (.g
  10 14 2)) (.n 24 (.n 12 (.s 12 12) (.n 32 (.s 8 24) (.s 12 20) (.g 6 10 2)) (.g 12 12 2)) (.s 4
  20) (.g 2 6 2)))) (.g 4 4 4)) (.n 4 (.n 12 (.n 28 (.n 14 (.s 14 14) (.n 22 (.n 16 (.s 4 12) (.s
  8 8) (.n 34 (.s 12 22) (.s 14 20) (.g 2 16 2))) (.s 8 14) (.g 2 22 2)) (.g 10 14 2)) (.s 8 20)
  (.g 2 10 2)) (.s 8 12) (.g 12 12 2)) (.s 4 4) (.g 4 4 4)) (.n 16 (.n 32 (.s 16 16) (.n 12 (.n 4
  (.s 4 12) (.n 28 (.s 12 16) (.s 4 28) (.g 2 10 2)) (.g 4 4 4)) (.s 12 20) (.g 12 12 2)) (.g 8 8
  2)) (.n 4 (.n 32 (.n 36 (.s 4 32) (.s 16 20) (.g 10 10 2)) (.s 16 16) (.g 8 8 2)) (.s 4 16) (.g
  4 4 4)) (.g 8 16 2)))

def tree10_86_74 : Tree :=
  .n 20 (.n 10 (.s 10 10) (.n 40 (.s 20 20) (.n 5 (.n 50 (.n 30 (.s 20 30) (.s 10 30)
  tree10_86_62) (.s 10 40) tree10_86_63) (.s 5 5) (.n 50 (.n 30 (.s 20 30) (.s 10 30) (.n 3 (.n 23
  (.s 3 20) (.n 47 (.s 3 47) (.n 7 (.n 17 (.s 3 17) (.s 17 23) (.n 63 (.n 70 (.s 7 63) (.s 23 47)
  (.n 13 (.s 7 13) (.s 10 13) (.g 13 17 5))) (.s 23 40) (.g 17 30 2))) (.s 7 40) (.g 7 7 2)) (.g 2
  5 5)) (.g 2 5 2)) (.n 7 (.n 13 (.s 7 13) (.s 3 10) (.n 43 (.s 7 43) (.s 3 40) (.n 14 (.s 7 7)
  (.n 25 (.s 25 25) (.n 26 (.n 22 (.n 48 (.s 22 26) (.n 51 (.n 58 (.s 7 51) (.s 10 48) (.g 5 13
  5)) (.s 3 48) (.g 5 30 2)) (.g 2 30 2)) (.s 3 22) (.g 5 22 2)) (.s 14 26) (.g 5 5 2)) (.g 2 25
  2)) (.g 13 14 2)))) (.s 3 7) (.g 7 7 2)) (.g 3 3 3))) (.s 10 40) (.g 5 5 5))) (.n 22
  tree10_86_64 (.n 12 (.n 32 (.s 12 20) (.s 10 22) (.n 8 (.s 8 12) (.n 4 (.n 14 (.n 16 (.s 4 12)
  (.s 8 8) (.n 34 (.s 14 20) (.n 24 (.s 4 20) (.s 10 24) (.n 42 (.n 56 (.s 14 42) (.s 22 34) (.g
  16 24 2)) (.s 8 34) (.g 2 24 2))) (.g 2 16 2))) (.s 8 14) (.g 2 14 2)) (.s 4 4) (.g 4 4 4)) (.g
  8 8 2))) (.s 10 12) (.g 12 12 2)) (.g 2 22 2))) tree10_86_67) (.n 10 (.n 40 (.n 5 (.s 5 5) (.n
  50 (.s 10 40) (.n 30 (.s 10 30) (.s 20 30) tree10_86_68) tree10_86_69) (.n 50 (.s 10 40) (.n 30
  (.s 10 30) (.s 20 30) (.n 3 (.n 7 (.s 3 7) (.n 13 (.s 3 10) (.s 7 13) (.n 43 (.s 3 40) (.s 7 43)
  (.n 14 (.n 25 (.n 26 (.s 14 26) (.n 22 (.s 3 22) (.n 48 (.n 51 (.s 3 48) (.n 58 (.s 10 48) (.s 7
  51) (.g 5 13 5)) (.g 5 30 2)) (.s 22 26) (.g 2 30 2)) (.g 5 22 2)) (.g 5 5 2)) (.s 25 25) (.g 2
  25 2)) (.s 7 7) (.g 13 14 2)))) (.g 7 7 2)) (.n 23 (.n 47 (.n 7 (.s 7 40) (.n 17 (.s 17 23) (.s
  3 17) (.n 63 (.s 23 40) (.n 70 (.s 23 47) (.s 7 63) (.n 13 (.s 10 13) (.s 7 13) (.g 13 17 5)))
  (.g 17 30 2))) (.g 7 7 2)) (.s 3 47) (.g 2 5 5)) (.s 3 20) (.g 2 5 2)) (.g 3 3 3))) (.g 5 5 5)))
  (.s 20 20) (.n 22 (.n 12 (.s 10 12) (.n 32 (.s 10 22) (.s 12 20) (.n 8 (.n 4 (.s 4 4) (.n 14 (.s
  8 14) (.n 16 (.s 8 8) (.s 4 12) (.n 34 (.n 24 (.s 10 24) (.s 4 20) (.n 42 (.s 8 34) (.n 56 (.s
  22 34) (.s 14 42) (.g 16 24 2)) (.g 2 24 2))) (.s 14 20) (.g 2 16 2))) (.g 2 14 2)) (.g 4 4 4))
  (.s 8 12) (.g 8 8 2))) (.g 12 12 2)) tree10_86_70 (.g 2 22 2))) (.s 10 10) tree10_86_73) (.g 2 2
  2)

def tree10_86_75 : Tree :=
  .n 2 (.n 4 (.s 2 2) (.n 8 tree10_86_7 (.s 4 4) (.n 1 (.s 1 1) tree10_86_9 tree10_86_10)) (.n 40
  (.n 1 (.s 1 1) (.n 20 (.s 20 20) (.n 19 (.n 21 (.s 2 19) (.s 1 20) tree10_86_12) (.s 1 19)
  tree10_86_14) tree10_86_21) tree10_86_22) (.n 1 (.s 1 1) tree10_86_29 tree10_86_30) (.g 4 4 4)))
  (.n 4 (.n 8 (.s 4 4) (.n 1 (.n 10 (.n 6 (.s 4 6) (.s 2 6) tree10_86_31) (.s 2 8) (.n 5 (.s 1 4)
  tree10_86_33 tree10_86_37)) (.s 1 1) (.n 10 (.n 6 (.s 4 6) (.s 2 6) (.n 20 (.s 10 10) (.n 5 (.s
  5 5) (.n 15 (.n 25 (.s 10 15) (.s 5 20) (.n 16 (.n 12 (.s 4 12) (.s 8 12) (.n 3 (.n 26 (.s 10
  16) (.n 32 (.s 16 16) (.n 34 (.n 58 (.n 50 (.s 16 34) (.n 55 (.s 3 55) (.s 5 50) (.g 1 6 6)) (.g
  1 1 6)) (.s 26 32) (.g 25 25 1)) (.s 2 32) (.g 1 25 1)) (.g 12 12 1)) (.g 6 12 1)) (.s 2 3) (.g
  1 3 1))) (.s 8 8) (.g 1 16 1))) (.s 5 15) (.g 1 6 1)) (.n 18 (.n 14 (.s 4 10) (.n 22 (.s 4 18)
  (.s 2 20) (.n 36 (.s 18 18) (.n 50 (.n 46 (.s 4 46) (.n 54 (.s 4 50) (.s 8 46) (.g 1 5 6)) (.g 1
  5 5)) (.s 14 36) (.g 5 5 5)) (.g 6 22 1))) (.g 1 5 1)) (.s 2 18) (.g 5 5 1))) (.g 6 6 1))) (.s 2
  8) (.g 1 1 1))) (.n 1 tree10_86_39 (.s 1 1) tree10_86_40)) (.s 2 2) (.n 40 (.n 1 tree10_86_47
  (.s 1 1) tree10_86_48) (.n 1 tree10_86_60 (.s 1 1) tree10_86_61) (.g 4 4 4))) tree10_86_74

def tree10_86 : Tree :=
  tree10_86_75

def tree11_94_0 : Tree :=
  .n 64 (.n 66 (.s 2 64) (.n 56 (.s 8 56) (.s 10 56) (.n 5 (.n 1 (.s 1 1) (.n 62 (.s 2 62) (.s 4
  62) (.n 3 (.s 2 3) (.s 1 3) (.n 32 (.s 32 32) (.n 16 (.s 8 8) (.s 16 16) (.n 13 (.s 5 8) (.n 59
  (.s 5 59) (.n 23 (.n 46 (.s 23 23) (.s 13 46) (.g 3 16 3)) (.s 10 13) (.g 6 23 3)) (.g 16 16 3))
  (.g 13 16 3))) (.g 3 32 3)))) (.g 1 1 6)) (.s 5 5) (.g 5 6 5))) (.g 6 6 6)) (.s 10 64) (.n 5 (.n
  3 (.s 2 3) (.n 1 (.s 1 1) (.s 1 3) (.n 7 (.s 2 5) (.s 3 4) (.n 70 (.n 62 (.s 8 62) (.n 65 (.s 5
  65) (.s 3 62) (.g 1 1 7)) (.g 1 7 6)) (.s 4 70) (.g 1 6 7)))) (.n 7 (.s 2 5) (.n 12 (.n 17 (.s 5
  12) (.s 7 10) (.n 20 (.s 8 12) (.s 10 10) (.g 17 20 3))) (.n 16 (.s 8 8) (.s 4 12) (.n 86 (.n 1
  (.s 1 1) (.n 73 (.n 78 (.s 5 73) (.s 4 74) (.n 81 (.s 5 81) (.s 7 74) (.n 24 (.n 48 (.s 24 24)
  (.n 49 (.s 24 49) (.s 1 48) (.g 6 16 3)) (.g 3 48 3)) (.s 12 12) (.g 3 24 6)))) (.s 1 73) (.g 3
  16 6)) (.g 1 6 1)) (.s 12 74) (.g 16 16 6))) (.n 78 (.n 39 (.s 39 39) (.n 70 (.s 8 70) (.s 4 70)
  (.n 37 (.n 29 (.s 8 29) (.s 10 29) (.n 1 (.s 1 1) (.n 86 (.s 8 78) (.n 85 (.n 32 (.s 5 32) (.s 7
  32) (.n 11 (.n 9 (.s 2 9) (.s 1 9) (.n 87 (.s 2 85) (.s 1 86) (.g 3 3 9))) (.s 1 10) (.g 11 32
  3))) (.s 1 85) (.g 29 29 3)) (.g 3 29 6)) (.g 1 1 3))) (.s 37 37) (.g 6 37 3))) (.g 6 6 3)) (.s
  4 74) (.g 12 12 6))) (.g 3 7 6))) (.s 5 5) (.g 5 5 6))

def tree11_94_1 : Tree :=
  .n 64 (.n 66 (.s 2 64) (.n 56 (.s 8 56) (.s 10 56) (.n 5 (.n 1 (.s 1 1) (.n 62 (.s 2 62) (.s 4
  62) (.n 3 (.s 2 3) (.s 1 3) (.n 32 (.s 32 32) (.n 36 (.n 9 (.s 5 9) (.s 1 9) (.n 38 (.s 2 36)
  (.n 16 (.s 2 14) (.s 16 16) (.n 19 (.s 5 14) (.s 19 19) (.g 16 19 3))) (.g 9 38 3))) (.s 4 32)
  (.g 3 6 3)) (.g 3 32 3)))) (.g 1 1 6)) (.s 5 5) (.g 5 6 5))) (.g 6 6 6)) (.n 3 (.n 5 (.s 2 3)
  (.s 5 5) (.n 7 (.s 7 7) (.n 57 (.n 55 (.s 2 55) (.n 65 (.s 8 57) (.s 10 55) (.g 5 6 6)) (.g 5 5
  5)) (.s 7 57) (.g 6 6 5)) (.g 5 6 7))) (.n 1 (.s 1 1) (.s 1 3) (.n 16 (.s 2 14) (.n 19 (.n 11
  (.s 8 11) (.n 21 (.s 2 19) (.s 10 11) (.g 6 6 1)) (.g 1 1 1)) (.s 3 16) (.g 1 19 6)) (.g 1 6
  1))) (.n 60 (.n 68 (.s 8 60) (.s 4 64) (.n 7 (.s 7 7) (.n 11 (.n 71 (.s 11 60) (.s 7 64) (.n 22
  (.s 8 14) (.n 44 (.n 12 (.s 2 12) (.s 10 12) (.n 42 (.s 2 42) (.s 22 42) (.g 3 12 3))) (.s 22
  22) (.g 3 44 3)) (.g 22 22 3))) (.s 4 7) (.g 3 11 6)) (.g 7 7 6))) (.s 4 60) (.g 3 3 6))) (.n 5
  (.n 1 (.s 1 1) (.n 3 (.s 2 3) (.s 1 3) (.n 7 (.s 2 5) (.n 17 (.n 34 (.s 17 17) (.n 41 (.n 33 (.s
  8 33) (.s 1 33) (.g 3 3 3)) (.s 7 34) (.g 6 41 3)) (.g 3 34 3)) (.s 7 10) (.g 3 17 6)) (.g 3 7
  6))) (.g 1 64 1)) (.s 5 5) (.g 5 5 6))

def tree11_94_2 : Tree :=
  .n 41 (.n 33 (.s 8 33) (.n 39 (.s 2 39) (.s 6 33) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s 2 11) (.s 4
  9) (.n 1 (.s 1 1) (.n 43 (.s 2 41) (.n 47 (.n 7 (.s 2 5) (.s 1 6) (.n 44 (.n 49 (.s 2 47) (.s 6
  43) (.n 12 (.n 19 (.s 8 11) (.n 53 (.s 12 41) (.n 52 (.s 5 47) (.s 1 52) (.n 82 (.s 41 41) (.n
  83 (.n 42 (.s 2 42) (.s 1 42) (.n 72 (.s 11 72) (.s 19 53) (.g 3 42 3))) (.s 1 82) (.g 7 49 3))
  (.g 3 52 3))) (.g 13 13 3)) (.g 3 19 3)) (.s 6 6) (.g 10 12 3))) (.s 1 43) (.g 7 10 3))) (.s 4
  43) (.g 10 10 3)) (.g 3 13 3)) (.g 1 3 1))) (.g 3 9 3)) (.n 7 (.s 2 5) (.s 4 7) (.n 37 (.n 44
  (.n 29 (.s 8 29) (.s 4 29) (.n 85 (.s 41 44) (.n 22 (.s 22 22) (.s 11 11) (.n 52 (.s 8 44) (.s
  33 52) (.g 3 22 3))) (.g 29 29 3))) (.s 11 33) (.g 7 10 3)) (.s 4 33) (.g 3 7 3))) (.n 1 (.s 1
  1) (.n 49 (.s 8 41) (.n 7 (.s 2 5) (.s 1 6) (.n 37 (.n 45 (.s 8 37) (.s 4 45) (.g 7 11 3)) (.s 4
  33) (.g 3 7 3))) (.g 11 11 3)) (.g 1 1 1)))) (.g 3 3 3)) (.n 47 (.n 45 (.s 2 45) (.s 4 41) (.n
  82 (.n 35 (.s 35 47) (.s 6 35) (.n 1 (.s 1 1) (.n 40 (.n 7 (.s 2 5) (.s 1 6) (.n 37 (.n 77 (.s 5
  77) (.n 80 (.s 2 80) (.n 73 (.n 76 (.n 9 (.s 9 73) (.n 33 (.s 33 40) (.n 15 (.n 39 (.s 2 37) (.s
  6 33) (.n 84 (.s 2 82) (.s 4 80) (.n 18 (.n 22 (.s 15 22) (.n 78 (.s 2 76) (.s 1 77) (.n 16 (.s
  2 16) (.s 6 16) (.g 16 35 3))) (.g 22 35 3)) (.s 9 9) (.g 18 39 3)))) (.s 6 9) (.g 3 15 3)) (.g
  3 3 3)) (.g 9 9 3)) (.s 1 76) (.g 3 10 7)) (.s 4 73) (.g 3 7 7)) (.g 7 10 7)) (.g 7 7 7)) (.s 4
  37) (.g 3 7 3))) (.s 1 40) (.g 3 10 3)) (.g 1 35 1))) (.s 41 41) (.g 10 45 3))) (.s 6 41) (.g 10
  10 3)) (.n 7 (.s 2 5) (.n 11 (.n 1 (.s 1 1) (.s 1 6) (.n 13 (.s 2 11) (.s 6 7) (.g 1 3 1))) (.s
  4 7) (.g 3 11 3)) (.g 7 7 3))

def tree11_94_3 : Tree :=
  .n 41 (.n 28 (.s 13 28) (.s 14 14) (.n 78 (.n 88 (.n 37 (.s 37 41) (.s 16 21) (.n 3 (.n 91 (.s 3
  88) (.s 14 77) (.n 18 (.n 9 (.s 9 9) (.n 23 (.s 18 23) (.s 9 14) (.g 23 23 5)) (.g 9 37 5)) (.s
  4 14) (.g 18 28 5))) (.s 1 3) (.g 5 5 3))) (.s 11 77) (.g 15 28 5)) (.s 1 77) (.g 5 28 5))) (.n
  55 (.n 82 (.s 13 69) (.s 41 41) (.n 22 (.n 32 (.n 57 (.s 2 55) (.s 16 41) (.n 7 (.n 63 (.s 8 55)
  (.s 14 63) (.n 9 (.s 2 7) (.n 91 (.s 22 69) (.s 14 77) (.n 23 (.s 23 32) (.s 9 14) (.g 23 23
  5))) (.g 9 9 5))) (.s 1 6) (.g 5 7 5))) (.s 11 21) (.g 5 32 5)) (.s 1 21) (.g 15 22 5))) (.s 14
  41) (.g 5 5 5)) (.n 3 (.n 91 (.n 22 (.s 22 69) (.s 1 21) (.n 72 (.s 3 69) (.n 82 (.s 13 69) (.n
  89 (.s 2 89) (.n 75 (.n 78 (.s 3 75) (.s 1 77) (.n 7 (.n 18 (.n 28 (.n 83 (.s 8 75) (.s 1 82)
  (.n 93 (.s 2 91) (.s 4 89) (.n 20 (.s 2 18) (.s 1 20) (.n 85 (.n 87 (.s 2 85) (.n 36 (.s 8 28)
  (.s 36 36) (.n 12 (.n 86 (.n 19 (.s 7 12) (.n 24 (.s 12 12) (.n 43 (.s 43 43) (.s 19 24) (.g 5
  43 5)) (.g 24 24 5)) (.g 19 19 5)) (.s 1 86) (.g 5 36 5)) (.s 1 11) (.g 12 36 5))) (.g 20 22 5))
  (.s 4 85) (.g 20 20 5))))) (.s 14 14) (.g 5 28 5)) (.s 4 14) (.g 15 18 5)) (.s 1 6) (.g 5 10
  7))) (.s 14 75) (.g 15 15 5)) (.g 22 22 5)) (.g 15 22 5)) (.g 5 22 5))) (.s 14 77) (.g 5 41 5))
  (.s 1 3) (.g 3 41 3))

def tree11_94_4 : Tree :=
  .n 1 (.s 1 1) (.n 7 (.n 15 (.s 7 8) (.s 1 15) (.n 17 (.n 87 (.n 80 (.s 7 80) (.n 81 (.s 12 69)
  (.s 1 80) (.n 18 (.s 18 69) (.n 79 (.s 8 79) (.s 1 79) (.n 14 (.s 2 12) (.s 4 14) (.g 14 20 5)))
  (.g 18 18 5))) (.g 15 20 5)) (.n 71 (.s 2 69) (.s 16 71) (.n 81 (.s 12 69) (.s 6 81) (.n 91 (.s
  22 69) (.s 4 87) (.n 9 (.s 2 7) (.n 13 (.n 18 (.n 31 (.s 13 18) (.n 14 (.s 2 12) (.n 23 (.n 41
  (.s 18 23) (.n 55 (.n 82 (.s 13 69) (.s 41 41) (.n 32 (.s 23 32) (.s 1 31) (.g 5 32 5))) (.s 14
  41) (.g 5 5 5)) (.g 5 41 5)) (.s 9 14) (.g 23 23 5)) (.n 32 (.n 64 (.s 32 32) (.n 23 (.n 55 (.s
  23 32) (.s 9 55) (.g 5 5 5)) (.s 23 64) (.g 23 23 5)) (.g 5 14 5)) (.s 1 31) (.g 14 32 5))) (.g
  5 31 5)) (.s 9 9) (.g 18 18 5)) (.s 4 9) (.g 13 13 5)) (.g 5 5 9))))) (.n 32 (.n 37 (.s 32 37)
  (.n 21 (.n 33 (.s 12 21) (.s 4 33) (.n 3 (.n 9 (.s 2 7) (.n 13 (.s 8 13) (.s 4 9) (.n 19 (.s 2
  17) (.n 91 (.s 22 69) (.n 18 (.s 3 18) (.s 1 18) (.n 24 (.s 2 22) (.n 25 (.s 3 22) (.s 1 24) (.n
  90 (.s 21 69) (.s 1 90) (.g 20 25 5))) (.g 18 24 5))) (.g 13 33 5)) (.g 13 19 5))) (.g 9 33 5))
  (.s 1 3) (.g 3 3 3))) (.s 16 21) (.g 21 21 5)) (.g 5 37 5)) (.s 16 16) (.g 10 32 5))) (.s 1 16)
  (.g 15 17 5))) (.s 1 6) (.g 7 7 7)) (.g 1 10 1)

def tree11_94_5 : Tree :=
  .n 7 (.n 9 (.s 2 7) (.n 14 (.s 7 7) (.n 13 (.n 18 (.n 23 (.n 55 (.n 15 (.s 2 13) (.s 1 14) (.n 3
  (.n 70 (.n 75 (.n 20 (.s 2 18) (.s 6 14) (.n 78 (.s 3 75) (.s 9 69) (.n 28 (.n 83 (.s 8 75) (.s
  14 69) (.n 17 (.n 19 (.s 2 17) (.n 38 (.s 17 38) (.s 19 19) (.n 88 (.s 13 75) (.s 19 69) (.g 5
  38 5))) (.g 19 19 5)) (.n 11 (.s 2 11) (.s 6 11) (.n 27 (.s 27 28) (.n 67 (.s 2 65) (.n 33 (.n
  61 (.s 28 33) (.s 6 61) (.g 5 11 5)) (.s 6 27) (.g 5 33 5)) (.g 11 11 5)) (.g 11 27 5))) (.n 16
  (.s 2 16) (.n 21 (.s 2 21) (.n 72 (.s 2 70) (.n 85 (.n 25 (.s 2 23) (.s 4 21) (.n 90 (.n 87 (.s
  2 85) (.n 27 (.s 27 28) (.s 6 21) (.n 92 (.s 2 90) (.n 88 (.s 2 88) (.s 1 87) (.n 26 (.s 2 26)
  (.n 36 (.s 8 28) (.s 36 36) (.n 86 (.n 91 (.n 93 (.s 2 91) (.s 1 92) (.n 43 (.s 43 43) (.s 26
  43) (.g 5 43 5))) (.s 1 91) (.g 10 36 5)) (.s 1 86) (.g 5 36 5))) (.g 17 26 5))) (.g 20 27 5)))
  (.g 17 25 5)) (.s 21 69) (.g 20 25 5))) (.s 16 69) (.g 20 20 5)) (.g 10 17 5)) (.g 17 21 5)) (.g
  16 17 5)))) (.s 14 14) (.g 5 28 5)))) (.s 6 69) (.g 15 15 5)) (.s 1 69) (.g 10 15 5)) (.s 1 3)
  (.g 3 15 5))) (.s 14 55) (.g 5 5 5)) (.s 9 14) (.g 5 23 5)) (.s 4 14) (.g 10 18 5)) (.s 1 13)
  (.g 5 13 5)) (.g 14 14 5)) (.g 9 9 5)) (.s 1 6) (.g 5 5 7)

def tree11_94_6 : Tree :=
  .n 88 (.n 80 (.s 8 80) (.n 85 (.s 3 85) (.n 90 (.s 2 88) (.n 66 (.s 22 66) (.s 14 66) (.n 11 (.s
  3 8) (.n 27 (.n 71 (.s 17 71) (.s 9 71) (.n 13 (.n 75 (.s 13 75) (.n 76 (.s 12 76) (.s 1 75) (.n
  26 (.s 13 13) (.n 81 (.s 7 81) (.s 1 80) (.n 18 (.n 86 (.s 2 86) (.s 1 85) (.n 36 (.s 18 18) (.n
  55 (.n 91 (.s 3 88) (.s 1 90) (.n 23 (.n 41 (.s 18 23) (.n 65 (.s 23 65) (.n 60 (.n 39 (.s 12
  27) (.s 26 39) (.n 89 (.n 28 (.s 27 28) (.s 9 19) (.n 83 (.s 23 60) (.n 37 (.s 18 37) (.s 1 36)
  (.n 87 (.s 2 87) (.s 4 83) (.g 5 37 5))) (.g 10 28 5))) (.s 1 89) (.g 5 39 5))) (.s 19 41) (.g 5
  10 5)) (.g 5 15 5)) (.g 5 41 5)) (.s 4 19) (.g 23 23 5))) (.s 19 36) (.g 5 5 5)) (.g 5 36 5)))
  (.s 1 18) (.g 18 18 5))) (.g 5 26 5))) (.g 5 25 5)) (.s 1 13) (.g 13 13 5))) (.s 11 16) (.g 5 27
  5)) (.g 10 11 5))) (.g 15 30 5)) (.g 10 30 5)) (.g 5 30 5)) (.n 44 (.s 22 22) (.s 44 44) (.n 94
  (.n 82 (.s 12 82) (.s 6 82) (.n 32 (.n 87 (.s 7 87) (.s 1 87) (.n 92 (.s 2 92) (.s 1 92) (.n 13
  (.n 21 (.s 8 13) (.n 42 (.n 55 (.s 13 42) (.n 84 (.s 42 42) (.s 4 84) (.n 34 (.s 2 32) (.s 21
  34) (.g 5 34 5))) (.g 5 5 5)) (.s 21 21) (.g 5 42 5)) (.g 21 21 5)) (.s 1 13) (.n 29 (.s 3 29)
  (.n 34 (.s 2 32) (.n 63 (.n 68 (.n 55 (.s 8 55) (.n 71 (.s 3 68) (.s 16 55) (.g 13 13 5)) (.g 5
  5 5)) (.s 34 34) (.g 10 13 5)) (.s 29 34) (.g 5 13 5)) (.g 13 34 5)) (.g 13 29 5))))) (.s 16 16)
  (.g 5 32 5))) (.s 1 93) (.g 5 44 5))) (.n 13 (.n 18 (.n 23 (.n 38 (.n 55 (.s 17 38) (.n 60 (.s
  22 38) (.n 36 (.s 2 36) (.s 19 36) (.n 39 (.s 17 22) (.s 16 39) (.n 89 (.n 86 (.s 3 86) (.n 61
  (.s 23 38) (.s 1 60) (.n 11 (.s 2 11) (.n 27 (.n 65 (.s 27 38) (.n 71 (.s 18 71) (.s 6 65) (.n
  21 (.s 2 21) (.s 21 65) (.g 5 21 5))) (.g 5 15 5)) (.s 11 16) (.g 5 27 5)) (.g 5 11 5))) (.g 5
  36 5)) (.s 4 89) (.g 5 39 5)))) (.g 5 10 5)) (.g 5 5 5)) (.s 19 19) (.g 5 38 5)) (.s 4 19) (.g
  20 23 5)) (.s 1 18) (.g 18 25 5)) (.s 1 13) (.g 13 30 5))

def tree11_94_7 : Tree :=
  .n 93 (.n 85 (.s 8 85) (.n 81 (.s 12 81) (.s 4 81) (.n 18 (.n 16 (.s 2 16) (.n 26 (.s 8 18) (.n
  91 (.s 2 91) (.s 6 85) (.n 23 (.n 36 (.s 18 18) (.n 31 (.s 8 23) (.n 41 (.s 18 23) (.n 55 (.n 32
  (.s 23 32) (.s 1 31) (.n 82 (.n 57 (.s 2 55) (.s 16 41) (.n 7 (.n 19 (.s 7 12) (.n 60 (.n 67 (.s
  7 60) (.s 26 41) (.n 17 (.n 27 (.s 27 55) (.s 1 26) (.n 77 (.s 17 60) (.s 36 41) (.g 5 27 5)))
  (.s 1 16) (.g 5 17 5))) (.s 19 41) (.g 5 10 5)) (.g 5 19 5)) (.s 1 6) (.g 5 7 5))) (.s 41 41)
  (.g 5 32 5))) (.s 14 41) (.g 5 5 5)) (.g 5 41 5)) (.g 5 31 5)) (.g 10 36 5)) (.s 9 14) (.g 23 23
  5))) (.g 10 26 5)) (.g 16 20 5)) (.s 4 14) (.g 18 18 5))) (.g 20 20 5)) (.n 77 (.n 65 (.s 12 65)
  (.n 80 (.s 3 77) (.n 85 (.s 8 77) (.n 79 (.s 2 77) (.s 1 79) (.n 24 (.s 12 12) (.n 89 (.s 12 77)
  (.s 4 85) (.n 11 (.s 3 8) (.n 17 (.n 22 (.n 55 (.s 22 55) (.n 94 (.s 17 77) (.s 1 93) (.n 44 (.s
  22 22) (.s 11 44) (.g 5 44 5))) (.g 5 5 5)) (.s 11 11) (.g 22 22 5)) (.s 6 11) (.g 17 17 5)) (.n
  33 (.n 66 (.s 33 33) (.s 1 65) (.g 10 11 5)) (.s 9 24) (.g 11 33 5)))) (.g 10 24 5))) (.g 20 20
  5)) (.g 15 20 5)) (.g 5 15 5)) (.n 16 (.s 8 8) (.s 16 77) (.n 71 (.n 81 (.n 63 (.s 8 63) (.s 14
  63) (.n 13 (.n 79 (.s 2 79) (.s 14 79) (.n 24 (.s 12 12) (.n 83 (.s 2 81) (.s 6 77) (.n 33 (.n
  66 (.s 33 33) (.n 94 (.s 13 81) (.s 1 93) (.n 38 (.s 33 38) (.s 14 24) (.n 11 (.s 2 11) (.s 11
  66) (.g 11 38 5)))) (.g 5 16 5)) (.s 9 24) (.g 5 33 5))) (.g 10 24 5))) (.s 1 13) (.g 5 13 5)))
  (.s 4 77) (.g 16 20 5)) (.s 6 71) (.g 10 16 5))) (.n 7 (.n 16 (.s 8 8) (.n 19 (.s 7 12) (.n 17
  (.n 22 (.n 25 (.s 3 22) (.s 6 19) (.n 30 (.s 8 22) (.s 14 16) tree11_94_6)) (.s 6 16) (.g 10 22
  5)) (.s 1 16) (.g 15 17 5)) (.g 5 19 5)) (.g 16 16 5)) (.s 1 6) (.g 7 7 7))) (.n 7 (.n 28 (.n 24
  (.s 12 12) (.n 19 (.s 7 12) (.n 33 (.n 38 (.n 43 (.n 55 (.s 12 43) (.n 30 (.s 2 28) (.s 6 24)
  (.n 18 (.n 31 (.s 2 31) (.s 24 31) (.n 81 (.s 38 43) (.n 61 (.s 18 43) (.s 6 55) (.n 11 (.s 3 8)
  (.n 26 (.s 2 26) (.s 26 55) (.n 22 (.n 76 (.s 33 43) (.n 65 (.s 22 43) (.s 11 65) (.g 5 15 5))
  (.g 5 26 5)) (.s 11 11) (.g 22 26 5))) (.g 5 11 5))) (.g 5 31 5))) (.s 1 18) (.g 18 30 5))) (.g
  5 5 5)) (.s 19 24) (.g 5 43 5)) (.s 14 24) (.g 10 38 5)) (.s 9 24) (.g 15 33 5)) (.g 5 19 5))
  (.g 24 24 5)) (.s 14 14) (.g 20 28 5)) (.s 1 6) (.g 10 20 7))

def tree11_94_8 : Tree :=
  .n 69 (.n 77 (.s 8 69) (.n 71 (.s 2 69) (.s 6 71) (.n 16 (.s 8 8) (.n 61 (.s 8 61) (.s 16 61)
  (.n 1 (.s 1 1) (.n 14 (.n 7 (.s 7 7) (.s 1 6) (.n 83 (.s 14 69) (.s 6 77) (.g 10 10 7))) (.n 13
  (.n 11 (.s 2 11) (.n 21 (.s 8 13) (.n 15 (.s 2 13) (.s 1 14) tree11_94_3) (.g 5 21 5)) (.g 5 11
  5)) (.s 1 13) (.g 13 13 5)) (.n 12 (.n 73 (.n 65 (.s 8 65) (.n 64 (.n 20 (.s 8 12) (.s 4 16) (.n
  75 (.s 2 73) (.n 85 (.s 12 73) (.n 79 (.n 32 (.s 32 32) (.s 16 16) (.n 91 (.s 12 79) (.s 6 85)
  (.g 14 32 5))) (.s 4 75) (.g 14 20 5)) (.g 20 20 5)) (.g 10 20 5))) (.s 1 64) (.g 5 14 5)) (.g
  10 10 5)) (.s 4 73) (.g 14 14 5)) (.s 4 12) (.g 12 14 5))) (.g 1 61 1))) (.g 10 16 5))) (.n 16
  (.s 8 8) (.n 22 (.n 20 (.s 2 20) (.s 4 16) (.n 12 tree11_94_4 (.s 4 12) (.g 12 20 5))) (.s 6 16)
  (.g 10 22 5)) (.g 16 16 5))) (.n 65 (.n 63 (.s 2 63) (.s 6 63) (.n 73 (.s 8 65) (.s 4 69) (.n 1
  (.s 1 1) tree11_94_5 (.g 1 63 1)))) (.s 4 65) (.g 10 10 5)) (.n 12 (.n 14 (.s 2 12) (.n 20 (.s 8
  12) (.s 6 14) (.n 1 (.s 1 1) (.n 3 (.n 15 (.s 3 12) (.s 1 14) (.n 9 (.s 3 9) tree11_94_7 (.g 9
  15 5))) (.s 1 3) (.n 7 (.n 19 (.s 7 12) (.n 33 (.n 21 (.s 12 21) (.n 35 (.s 2 33) (.s 14 21) (.g
  3 5 3)) (.g 21 21 3)) (.s 14 19) (.g 3 3 3)) (.g 5 19 5)) (.s 1 6) (.g 3 3 7))) (.g 1 10 1)))
  (.g 10 14 5)) (.s 6 6) (.g 12 12 5))

def tree11_94_9 : Tree :=
  .n 1 (.s 1 1) (.n 65 (.n 5 (.s 5 65) (.s 1 4) (.n 57 (.s 8 57) (.n 56 (.n 61 (.n 64 (.s 8 56)
  (.n 69 (.s 8 61) (.n 58 (.s 2 56) (.s 1 57) (.n 3 (.n 7 (.n 63 (.s 2 61) (.s 1 63) (.n 12 (.n 9
  (.s 2 7) (.n 66 (.n 74 (.s 8 66) (.n 73 (.s 3 70) (.s 1 73) (.n 14 (.s 2 12) (.n 78 (.s 8 70)
  (.s 4 74) (.n 28 (.s 28 28) (.s 14 14) (.g 5 28 5))) (.g 14 14 5))) (.g 10 10 6)) (.s 9 57) (.g
  6 6 6)) (.g 9 9 5)) (.s 12 57) (.g 6 12 5))) (.s 7 57) (.g 6 7 5)) (.s 1 3) (.g 3 10 5))) (.g 5
  10 6)) (.g 5 5 6)) (.s 4 57) (.g 6 10 5)) (.s 1 56) (.g 5 6 5)) (.g 6 6 5))) (.n 66 (.n 74 (.s 8
  66) (.n 64 (.s 2 64) (.s 1 64) (.n 5 (.n 78 (.s 8 70) (.s 4 74) (.n 3 (.s 2 3) (.s 1 3) (.n 7
  (.s 2 5) (.n 33 (.s 33 33) (.n 14 (.n 40 (.n 12 (.s 2 12) (.n 45 (.s 5 40) (.s 12 33) (.g 6 45
  3)) (.g 12 12 6)) (.s 7 33) (.g 3 10 3)) (.s 7 7) (.g 10 14 6)) (.g 3 3 3)) (.g 3 7 6)))) (.s 1
  4) (.g 5 5 6))) (.g 10 10 6)) (.s 1 65) (.g 6 6 6)) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 35 (.s 35
  35) (.n 36 (.n 28 (.s 8 28) (.n 31 (.s 5 31) (.s 4 31) (.n 7 (.s 2 5) (.s 7 28) (.g 7 31 3)))
  (.g 10 28 3)) (.s 1 35) (.g 3 6 3)) (.g 3 35 3))) (.s 1 4) (.g 10 10 5))) (.n 16 (.s 8 8) (.n 20
  (.n 12 (.s 8 12) (.s 4 12) (.n 72 (.s 2 70) (.n 56 (.n 76 (.s 20 56) (.s 4 72) (.g 10 12 6)) (.s
  16 56) (.g 1 1 6)) (.g 6 12 6))) (.s 4 16) (.g 1 10 1)) (.g 1 6 1))

def tree11_94_10 : Tree :=
  .n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) (.n 74 (.n 66 (.s 8 66) (.n 76 (.s 2 74) (.s 10 66) (.n
  16 (.s 8 8) (.n 82 (.s 8 74) (.s 16 66) (.n 14 (.n 7 (.s 7 7) (.n 11 (.n 12 (.s 2 12) (.s 4 12)
  (.n 72 (.s 2 72) (.n 88 (.s 14 74) (.s 16 72) (.n 17 (.n 3 (.s 3 8) (.s 3 4) (.n 33 (.n 36 (.n 1
  (.s 1 1) (.n 25 (.s 8 17) (.n 9 (.s 2 9) (.s 1 9) (.n 15 (.s 2 15) (.s 1 15) (.n 34 (.s 2 34)
  (.n 35 (.s 2 33) (.s 1 34) (.n 26 (.n 65 (.n 40 (.s 14 26) (.n 39 (.s 26 39) (.s 1 39) (.g 3 9
  3)) (.g 9 40 3)) (.s 1 65) (.g 3 35 3)) (.s 1 25) (.g 26 35 3))) (.g 15 34 3)))) (.g 3 25 6))
  (.g 3 76 1)) (.s 36 36) (.g 3 6 3)) (.s 33 33) (.g 3 3 3))) (.s 7 10) (.g 17 17 6))) (.g 6 12
  6))) (.s 4 7) (.g 11 11 6)) (.g 6 7 7)) (.s 4 10) (.g 14 14 6))) (.g 6 16 6))) (.g 6 6 6))
  tree11_94_0 (.n 14 tree11_94_1 (.s 4 10) (.g 6 14 6)))) (.n 6 (.s 2 6) (.n 5 (.n 3 (.s 2 3) (.s
  3 3) tree11_94_2) (.n 1 (.s 1 1) (.s 1 4) (.n 11 (.n 3 (.s 3 8) (.s 3 3) (.n 13 (.s 2 11) (.n 9
  (.s 2 9) (.s 4 5) (.n 19 (.s 8 11) (.s 6 13) (.g 1 9 1))) (.g 1 3 1))) (.s 5 6) (.g 1 1 1)))
  tree11_94_8) (.n 70 tree11_94_9 (.n 66 (.n 74 (.s 8 66) (.s 4 70) (.g 10 10 6)) (.s 4 66) (.g 6
  6 6)) (.g 6 10 6)))

def tree11_94_11 : Tree :=
  .n 44 (.n 49 (.s 5 44) (.n 88 (.s 44 44) (.n 78 (.n 89 (.n 39 (.s 5 39) (.s 1 38) (.n 6 (.n 15
  (.s 6 9) (.n 42 (.s 2 42) (.s 4 38) (.n 12 (.s 6 6) (.n 53 (.s 9 44) (.s 4 49) (.n 13 (.n 23 (.n
  55 (.s 23 55) (.n 43 (.n 86 (.s 43 43) (.n 34 (.s 9 34) (.s 4 34) (.n 87 (.s 2 87) (.s 1 86) (.n
  26 (.s 13 13) (.s 12 26) (.g 26 34 3)))) (.g 14 45 3)) (.s 12 43) (.g 8 8 3)) (.g 14 14 3)) (.s
  15 23) (.g 3 23 3)) (.s 1 12) (.g 13 13 3))) (.g 3 12 3))) (.g 3 15 3)) (.s 1 6) (.g 6 6 3)))
  (.s 1 88) (.g 3 14 8)) (.s 10 78) (.g 3 3 8)) (.g 8 8 8)) (.g 8 14 3)) (.n 43 (.n 88 (.n 52 (.s
  9 43) (.n 86 (.s 2 86) (.n 83 (.s 5 83) (.n 34 (.s 9 34) (.s 4 34) (.n 48 (.s 5 43) (.s 4 44)
  (.n 18 (.s 9 9) (.n 79 (.s 9 79) (.s 4 79) (.n 6 (.n 26 (.n 15 (.s 6 9) (.n 94 (.s 6 88) (.n 13
  (.s 13 13) (.n 90 (.s 2 88) (.s 4 86) (.n 29 (.n 93 (.s 5 88) (.s 1 93) (.n 32 (.s 6 26) (.n 37
  (.s 6 37) (.s 1 37) (.n 67 (.n 17 (.s 9 17) (.s 1 17) (.n 61 (.s 6 61) (.n 60 (.n 28 (.s 2 26)
  (.s 4 28) (.n 24 (.s 2 24) (.n 62 (.s 2 60) (.s 1 61) (.n 12 (.s 6 6) (.s 1 12) (.n 23 (.s 6 23)
  (.s 1 23) (.g 12 23 3)))) (.g 24 28 3))) (.s 1 60) (.g 3 60 3)) (.g 17 17 3))) (.s 15 52) (.g 3
  37 3))) (.g 32 34 3))) (.s 15 29) (.g 29 34 3))) (.g 8 13 3)) (.g 8 14 8)) (.g 3 15 3)) (.s 18
  26) (.g 26 26 3)) (.s 1 6) (.g 11 14 6))) (.g 3 18 3)))) (.g 11 45 3)) (.g 14 45 3)) (.g 11 14
  3)) (.s 44 44) (.g 8 8 8)) (.s 1 43) (.g 8 8 3)) (.g 3 14 3)

def tree11_94_12 : Tree :=
  .n 56 (.n 58 (.s 2 56) (.n 54 (.s 2 54) (.s 4 54) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 59 (.s 3 56)
  (.s 1 58) (.n 9 (.s 2 7) (.n 10 (.s 3 7) (.s 1 9) (.n 29 (.n 63 (.s 7 56) (.n 31 (.s 2 29) (.n
  85 (.s 29 56) (.n 22 (.s 7 22) (.s 9 22) (.n 72 (.n 89 (.n 75 (.s 3 72) (.n 17 (.s 17 72) (.s 17
  58) (.g 17 22 5)) (.g 8 22 5)) (.s 4 85) (.g 22 22 5)) (.s 9 63) (.g 5 22 5))) (.g 5 8 8)) (.g 8
  31 5)) (.g 8 10 5)) (.s 29 29) (.g 10 29 5))) (.g 5 9 5))) (.s 1 6) (.g 5 7 8)) (.g 6 6 8)) (.s
  1 3) (.g 3 54 3))) (.g 5 8 5)) (.n 55 (.n 57 (.s 2 55) (.s 1 56) (.n 3 (.n 6 (.s 3 3) (.n 58 (.s
  3 55) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 29 (.n 60 (.n 31 (.s 2 29) (.n 63 (.s 3 60) (.n 87 (.n
  90 (.s 3 87) (.n 62 (.s 2 60) (.s 1 62) (.n 12 (.n 9 (.s 2 7) (.n 65 (.n 27 (.s 2 27) (.s 4 27)
  (.n 77 (.s 12 65) (.n 30 (.s 30 30) (.s 1 30) (.n 89 (.s 2 87) (.s 1 89) (.n 14 (.s 2 12) (.s 14
  63) (.g 14 30 5)))) (.g 5 27 5))) (.s 9 56) (.g 10 10 5)) (.g 8 9 5)) (.s 6 6) (.g 5 12 5))) (.g
  8 10 8)) (.s 31 56) (.g 5 10 8)) (.g 8 10 5)) (.g 8 31 5)) (.s 4 56) (.g 5 10 5)) (.s 29 29) (.g
  10 29 5))) (.s 1 6) (.g 5 7 5)) (.g 5 8 5)) (.g 6 6 5)) (.s 1 3) (.n 52 (.n 53 (.s 2 53) (.n 54
  (.s 2 52) (.s 1 53) (.g 3 54 3)) (.g 3 5 5)) (.s 4 52) (.g 5 52 3)))) (.s 1 55) (.g 5 5 5)) (.n
  3 (.n 6 (.s 3 3) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 55 (.n 58 (.s 3 55) (.n 29 (.n 31 (.s 2 29)
  (.n 62 (.s 7 55) (.s 4 58) (.n 12 (.n 9 (.s 2 7) (.n 32 (.s 3 29) (.s 1 31) (.n 15 (.s 3 12) (.s
  6 9) (.n 24 (.s 12 12) (.n 82 (.n 75 (.s 7 75) (.n 22 (.s 7 22) (.s 9 22) (.n 17 (.s 12 17) (.s
  17 58) (.g 17 22 5))) (.g 15 15 5)) (.s 24 58) (.g 5 32 5)) (.g 15 24 5)))) (.g 8 9 5)) (.s 6 6)
  (.g 5 12 5))) (.g 8 31 5)) (.s 29 29) (.g 10 29 5)) (.g 5 8 5)) (.n 61 (.n 58 (.s 3 58) (.n 63
  (.s 2 61) (.n 29 (.n 31 (.s 2 29) (.n 59 (.s 2 59) (.s 1 58) (.n 9 (.s 2 7) (.n 64 (.s 3 61) (.s
  1 63) (.n 14 (.s 7 7) (.n 27 (.s 2 27) (.s 4 27) (.n 12 (.n 22 (.s 7 22) (.s 9 22) (.n 17 (.s 12
  17) (.s 14 17) (.g 17 22 5))) (.s 6 6) (.g 12 27 5))) (.g 5 14 5))) (.g 5 9 5))) (.g 8 31 5))
  (.s 29 29) (.g 10 29 5)) (.g 8 10 5)) (.g 5 8 5)) (.s 6 55) (.g 8 8 5)) (.g 5 5 5))) (.s 1 6)
  (.g 5 7 8)) (.g 5 6 5)) (.s 1 3) (.g 3 8 5))

def tree11_94_13 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 38 (.n 33 (.s 5 33) (.n 43 (.s 5 38) (.n 10 (.s 5 5) (.s 10 33)
  (.n 47 (.n 40 (.s 2 38) (.n 45 (.s 2 45) (.n 85 (.s 38 47) (.s 40 45) (.g 3 10 8)) (.g 8 10 3))
  (.g 3 10 3)) (.s 4 43) (.g 10 10 3))) (.g 8 8 3)) (.g 3 3 3)) (.n 45 (.n 43 (.s 2 43) (.n 47 (.s
  2 45) (.s 4 43) (.n 10 (.s 5 5) (.n 33 (.n 78 (.s 33 45) (.n 77 (.n 82 (.s 5 77) (.s 4 78) (.g 8
  47 3)) (.s 1 77) (.g 3 47 3)) (.g 3 3 8)) (.s 10 33) (.g 3 3 3)) (.g 10 10 3))) (.g 8 8 3)) (.n
  83 (.n 88 (.s 5 83) (.n 43 (.n 7 (.s 2 5) (.s 7 38) (.n 41 (.s 2 41) (.s 4 41) (.g 7 7 3))) (.s
  43 45) (.g 8 8 3)) (.g 8 8 8)) (.s 38 45) (.g 3 8 8)) (.n 10 (.s 5 5) (.n 9 (.n 11 (.s 2 9) (.s
  1 10) (.n 7 (.s 2 5) (.n 14 (.s 5 9) (.s 4 10) tree11_94_11) (.g 7 11 3))) (.s 1 9) (.g 9 9 3))
  (.g 8 10 3))) (.g 3 8 3))) (.s 1 4) (.n 84 (.n 82 (.s 2 82) (.n 86 (.s 2 84) (.s 4 82) (.n 3 (.n
  6 (.s 3 3) (.n 7 (.n 88 (.n 9 (.s 2 7) (.n 81 (.s 3 81) (.s 1 81) (.n 18 (.n 10 (.s 3 7) (.s 1
  9) (.n 90 (.s 2 88) (.n 91 (.s 3 88) (.s 1 90) (.n 41 (.n 14 (.s 7 7) (.n 23 (.s 18 23) (.s 9
  14) (.g 23 23 5)) (.g 5 14 8)) (.s 41 41) (.g 5 41 5))) (.g 8 10 8))) (.s 9 9) (.g 18 18 5)))
  (.g 5 9 8)) (.s 6 82) (.g 8 8 8)) (.s 1 6) (.g 7 7 8)) (.g 6 8 8)) (.s 1 3) (.n 78 (.n 83 (.n 6
  (.s 6 78) (.n 80 (.s 2 78) (.n 7 (.n 40 (.n 9 (.s 2 7) (.n 38 (.s 2 38) (.n 37 (.n 35 (.s 2 35)
  (.n 36 (.n 81 (.s 2 81) (.s 1 80) (.n 18 (.s 18 18) (.s 9 9) (.g 18 18 5))) (.s 1 35) (.g 5 36
  5)) (.g 3 5 3)) (.s 1 37) (.g 5 5 3)) (.g 3 8 3)) (.g 5 9 8)) (.s 40 40) (.g 5 8 3)) (.s 1 6)
  (.g 7 7 8)) (.g 3 5 8)) (.g 6 8 8)) (.s 1 82) (.g 3 8 8)) (.s 4 78) (.g 3 3 8)))) (.g 5 5 8))
  (.n 85 (.n 88 (.n 83 (.s 2 83) (.s 1 83) (.n 3 (.s 3 85) (.s 1 3) (.g 3 8 8))) (.s 4 84) (.g 8 8
  8)) (.s 1 84) (.g 5 8 8)) tree11_94_12)

def tree11_94_14 : Tree :=
  .n 13 (.n 11 (.s 2 11) (.n 15 (.s 2 13) (.s 4 11) (.n 5 (.s 5 13) (.n 9 (.s 9 9) (.s 4 5) (.n 26
  (.s 13 13) (.n 16 (.s 2 16) (.s 5 11) (.n 6 (.n 3 (.s 3 3) (.n 31 (.s 13 18) (.s 5 26) (.n 7 (.s
  6 7) (.s 3 4) (.g 7 15 1))) (.g 3 3 1)) (.s 5 6) (.g 1 6 1))) (.g 8 9 1))) (.g 1 5 1))) (.g 1 1
  1)) (.n 9 (.s 9 9) (.s 4 9) (.n 26 (.n 7 (.n 11 (.s 7 11) (.n 25 (.s 7 18) (.n 24 (.s 2 24) (.s
  11 13) (.n 14 (.s 7 7) (.s 11 14) (.g 1 14 1))) (.g 8 8 1)) (.g 1 1 1)) (.n 11 (.n 20 (.s 2 18)
  (.s 7 13) (.n 3 (.n 37 (.s 11 26) (.n 30 (.n 19 (.s 11 19) (.n 6 (.s 3 3) (.s 6 7) (.n 23 (.s 3
  23) (.s 4 19) (.g 6 8 1))) (.g 1 9 1)) (.s 7 30) (.g 1 20 1)) (.g 8 20 1)) (.s 3 4) (.g 3 8 1)))
  (.s 4 7) (.g 1 1 1)) (.n 24 (.s 2 24) (.n 11 (.n 20 (.s 2 18) (.s 4 20) (.n 37 (.s 11 26) (.s 13
  24) (.g 8 20 1))) (.s 11 13) (.g 1 1 1)) (.g 7 8 1))) (.s 13 13) (.g 8 9 1))) (.n 27 (.n 25 (.s
  2 25) (.n 29 (.s 2 27) (.s 4 25) (.n 3 (.n 21 (.s 3 18) (.s 4 21) (.n 6 (.s 3 3) (.n 10 (.n 12
  (.s 2 10) (.s 6 6) (.g 8 12 1)) (.s 4 6) (.g 10 10 1)) (.g 6 6 1))) (.n 7 (.n 11 (.s 7 11) (.n
  14 (.s 7 7) (.s 3 11) (.n 36 (.s 18 18) (.s 11 25) (.g 13 14 1))) (.g 1 1 1)) (.s 3 4) (.g 7 13
  1)) (.g 1 3 1))) (.g 8 8 1)) (.n 23 (.n 25 (.s 2 23) (.n 21 (.s 2 21) (.s 4 21) (.n 31 (.n 29
  (.s 2 29) (.s 4 25) (.n 46 (.s 23 23) (.n 19 (.n 12 (.s 12 19) (.n 38 (.s 19 19) (.n 6 (.n 11
  (.n 3 (.s 3 3) (.n 7 (.s 7 11) (.s 3 4) (.g 7 13 1)) (.g 1 3 1)) (.s 11 27) (.g 1 1 1)) (.s 6 6)
  (.g 6 6 1)) (.g 8 21 1)) (.g 8 12 1)) (.s 19 27) (.g 1 19 1)) (.g 8 29 1))) (.s 4 27) (.g 1 21
  1))) (.g 8 8 1)) (.s 4 23) (.g 1 13 1)) (.n 9 (.s 9 9) (.n 5 (.n 3 (.s 2 3) (.n 23 (.s 5 18) (.n
  7 (.s 2 5) (.s 3 4) (.n 20 (.s 2 18) (.s 3 20) (.n 36 (.s 18 18) (.n 72 (.n 74 (.s 2 72) (.n 77
  (.s 5 72) (.s 3 74) (.g 1 13 7)) (.g 1 1 8)) (.s 36 36) (.g 1 8 7)) (.g 7 20 1)))) (.g 1 13 1))
  (.g 1 3 1)) (.s 4 5) (.g 5 13 1)) (.g 9 9 1)))

def tree11_94_15 : Tree :=
  .n 12 (.n 14 (.s 2 12) (.s 4 14) (.n 24 (.s 12 12) (.n 6 (.s 6 6) (.s 6 18) (.n 7 (.n 9 (.s 2 7)
  (.s 9 9) (.n 19 (.s 7 12) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 4 21) (.g 8 8 1)) (.g 6 6
  1)) (.s 4 19) (.g 6 8 1)) (.g 1 9 1))) (.n 25 (.n 31 (.n 37 (.s 12 25) (.n 56 (.s 25 31) (.n 61
  (.n 63 (.s 2 61) (.s 7 56) (.g 1 8 6)) (.s 24 37) (.g 1 6 6)) (.g 1 1 6)) (.g 14 14 1)) (.s 7
  24) (.g 8 14 1)) (.s 7 18) (.g 8 8 1)) (.n 22 (.n 11 (.s 11 11) (.n 29 (.n 17 (.s 12 17) (.n 31
  (.s 2 29) (.n 62 (.n 74 (.s 12 62) (.n 91 (.s 29 62) (.s 17 74) (.g 14 14 7)) (.g 6 14 6)) (.s
  31 31) (.g 1 7 6)) (.g 8 14 1)) (.g 1 7 1)) (.s 11 18) (.g 6 14 1)) (.g 1 1 1)) (.s 4 18) (.g 6
  7 1)))) (.g 1 14 1))) (.n 7 (.n 9 (.s 2 7) (.s 9 9) (.n 14 (.s 7 7) (.s 4 14) (.n 24 (.n 26 (.s
  2 24) (.n 31 (.s 7 24) (.n 22 (.s 2 22) (.s 4 18) (.n 5 (.s 2 5) (.s 5 26) (.g 5 8 1))) (.g 8 14
  1)) (.g 8 9 1)) (.s 12 12) (.g 1 14 1)))) (.n 11 (.n 9 (.s 2 9) (.s 9 9) (.n 19 (.n 22 (.s 11
  11) (.s 4 18) (.n 5 (.n 14 (.s 5 14) (.s 4 14) (.n 24 (.s 5 19) (.s 12 12) (.g 1 14 1))) (.s 5
  7) (.g 5 8 1))) (.s 7 12) (.g 1 9 1))) (.s 4 7) (.g 1 1 1)) (.n 24 (.n 22 (.s 2 22) (.s 4 18)
  (.n 6 (.n 30 (.s 6 24) (.s 12 18) (.n 14 (.n 20 (.s 6 14) (.n 38 (.s 14 24) (.s 18 20) (.g 7 22
  1)) (.g 1 20 1)) (.s 4 14) (.g 7 14 1))) (.s 6 6) (.g 6 7 1))) (.s 12 12) (.g 7 8 1))) (.n 22
  (.n 11 (.s 11 11) (.n 29 (.n 7 (.s 7 22) (.s 4 7) (.n 24 (.s 2 22) (.n 28 (.n 20 (.s 2 20) (.s 4
  20) (.n 36 (.n 30 (.s 2 28) (.n 72 (.s 36 36) (.n 41 (.n 83 (.n 77 (.s 36 41) (.n 81 (.s 2 81)
  (.s 4 77) (.g 1 8 8)) (.g 7 7 7)) (.s 11 72) (.g 8 12 7)) (.s 11 30) (.g 12 20 1)) (.g 1 8 7))
  (.g 1 20 1)) (.s 18 18) (.g 7 20 1))) (.s 4 24) (.g 7 12 1)) (.g 7 8 1))) (.s 11 18) (.g 8 12
  1)) (.g 1 1 1)) (.s 4 18) (.g 1 12 1))

def tree11_94_16 : Tree :=
  .n 8 (.n 6 (.s 2 6) (.s 3 3) (.n 7 (.s 2 5) (.n 46 (.s 2 44) (.n 10 (.s 2 8) (.s 3 7) (.n 52 (.s
  8 44) (.n 15 (.n 23 (.s 8 15) (.s 23 23) (.n 59 (.s 15 44) (.s 7 52) (.n 13 (.s 2 13) (.n 17 (.s
  2 15) (.n 65 (.n 63 (.s 2 63) (.s 17 46) (.g 4 23 4)) (.s 13 52) (.g 6 23 4)) (.g 6 17 4)) (.g
  10 13 4)))) (.n 16 (.s 8 8) (.s 1 15) (.n 22 (.s 22 22) (.s 7 15) (.n 92 (.n 48 (.s 44 48) (.n
  94 (.s 2 92) (.s 46 48) (.n 24 (.n 36 (.s 8 36) (.n 29 (.s 5 24) (.s 7 29) (.g 29 29 4)) (.g 22
  36 4)) (.s 24 24) (.g 16 24 6))) (.g 6 6 4)) (.s 46 46) (.g 16 22 6)))) (.n 55 (.n 50 (.s 5 50)
  (.n 57 (.s 2 55) (.s 7 50) (.g 6 15 4)) (.g 4 10 4)) (.s 3 52) (.g 4 15 4))) (.g 6 10 4))) (.g 4
  6 4)) (.g 6 7 4))) (.n 9 (.n 7 (.s 2 5) (.s 1 7) (.n 6 (.n 50 (.s 6 44) (.n 11 (.s 2 9) (.s 3 8)
  (.n 51 (.n 58 (.n 53 (.s 2 51) (.s 3 50) (.n 10 (.s 5 5) (.n 13 (.n 71 (.s 13 58) (.n 74 (.n 18
  (.s 5 13) (.s 8 10) (.n 61 (.s 13 61) (.s 10 61) (.g 7 18 4))) (.s 3 71) (.g 4 7 7)) (.g 4 4 7))
  (.s 3 10) (.g 4 13 4)) (.g 7 10 4))) (.s 8 50) (.g 11 11 4)) (.s 1 50) (.g 4 11 4))) (.g 7 7 4))
  (.s 3 3) (.g 6 7 4))) (.s 1 8) (.g 4 9 4)) (.n 88 (.s 44 44) (.n 89 (.n 87 (.s 2 87) (.s 1 87)
  (.n 7 (.s 2 5) (.n 91 (.s 2 89) (.s 3 88) (.n 6 (.n 11 (.s 5 6) (.n 10 (.s 5 5) (.s 1 10) (.n 45
  (.s 44 45) (.n 50 (.s 6 44) (.n 43 (.n 48 (.s 5 43) (.s 3 45) (.g 4 8 4)) (.s 7 43) (.g 8 43 4))
  (.g 4 10 4)) (.g 10 45 4))) (.g 4 11 8)) (.s 1 6) (.g 6 49 4))) (.g 7 8 8))) (.s 1 88) (.g 4 49
  4)) (.g 8 8 8))

def tree11_94_17 : Tree :=
  .n 86 (.s 2 84) (.n 90 (.s 6 84) (.n 48 (.n 37 (.n 39 (.s 2 37) (.s 3 39) (.n 83 (.n 47 (.s 37
  47) (.s 5 42) (.n 91 (.n 7 (.s 7 37) (.n 79 (.n 81 (.s 2 79) (.s 5 81) (.n 85 (.s 2 83) (.s 1
  85) (.n 10 (.n 93 (.s 2 91) (.s 3 90) (.n 11 (.s 11 37) (.n 18 (.n 9 (.s 9 9) (.n 12 (.s 2 10)
  (.s 1 11) (.n 33 (.n 35 (.s 2 33) (.s 7 35) (.n 22 (.s 22 22) (.s 11 11) (.g 22 35 4))) (.s 9
  33) (.g 12 33 4))) (.g 4 9 8)) (.s 7 11) (.g 18 39 4)) (.g 11 46 4))) (.s 3 7) (.g 10 39 4))))
  (.s 7 79) (.g 4 39 4)) (.g 4 7 4)) (.s 1 90) (.g 8 47 4))) (.s 3 83) (.g 8 39 4))) (.s 5 37) (.n
  81 (.n 83 (.s 2 81) (.s 3 83) (.n 10 (.n 39 (.n 87 (.s 6 81) (.s 1 86) (.n 91 (.s 10 81) (.s 1
  90) (.n 9 (.s 9 39) (.n 14 (.n 7 (.s 7 7) (.n 12 (.s 2 10) (.s 3 9) (.n 35 (.n 33 (.s 2 33) (.s
  9 33) (.n 22 (.s 22 22) (.n 11 (.n 15 (.n 73 (.s 11 73) (.n 80 (.n 21 (.s 6 15) (.s 1 21) (.n 78
  (.s 2 78) (.s 5 73) (.g 21 21 4))) (.s 7 73) (.g 4 4 8)) (.g 4 33 4)) (.s 7 15) (.g 4 15 8)) (.s
  11 11) (.g 4 11 8)) (.g 22 33 4))) (.s 7 35) (.g 12 35 4))) (.g 4 7 8)) (.s 5 9) (.g 14 37 4))
  (.g 9 46 4)))) (.s 3 39) (.g 8 39 4)) (.s 5 5) (.g 10 37 4))) (.s 5 81) (.g 8 37 4))) (.s 42 48)
  (.g 4 8 4)) (.g 8 46 4)) (.g 4 46 4)

def tree11_94_18 : Tree :=
  .n 39 (.n 82 (.s 39 43) (.n 83 (.s 39 44) (.s 1 82) (.n 41 (.s 2 39) (.s 41 41) (.n 6 (.n 10 (.n
  81 (.n 85 (.n 79 (.s 2 79) (.s 3 79) (.n 91 (.s 6 85) (.s 3 88) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s
  2 11) (.n 14 (.n 12 (.s 2 10) (.s 1 12) (.n 16 (.s 2 14) (.s 3 13) (.n 22 (.s 11 11) (.s 9 13)
  (.n 21 (.s 10 11) (.n 29 (.s 10 29) (.n 33 (.s 6 33) (.n 70 (.s 11 70) (.n 62 (.n 35 (.n 27 (.s
  27 35) (.n 48 (.s 14 48) (.s 21 27) (.g 4 8 4)) (.g 16 27 4)) (.s 35 35) (.g 8 35 4)) (.s 29 33)
  (.g 4 22 4)) (.g 12 22 4)) (.g 22 33 4)) (.g 22 29 4)) (.g 21 22 4))))) (.s 1 13) (.g 14 41 4))
  (.g 13 42 4)) (.g 9 42 4)) (.n 14 (.n 12 (.s 2 10) (.s 1 11) (.n 16 (.s 2 14) (.s 5 11) (.n 22
  (.s 22 22) (.s 11 11) (.n 25 (.s 14 25) (.n 29 (.s 10 29) (.n 33 (.s 6 33) (.n 62 (.n 66 (.n 27
  (.s 27 39) (.n 52 (.s 10 52) (.s 25 27) (.g 4 12 4)) (.g 16 27 4)) (.s 33 33) (.g 8 22 4)) (.s
  29 33) (.g 4 22 4)) (.g 22 33 4)) (.g 22 29 4)) (.g 22 25 4))))) (.s 3 11) (.g 14 41 4)) (.g 4
  11 8)))) (.s 1 85) (.g 8 41 4)) (.s 1 81) (.g 4 41 4)) (.s 5 5) (.g 10 41 4)) (.s 1 5) (.g 6 41
  4)))) (.g 4 42 4)) (.n 47 (.n 49 (.s 2 47) (.s 39 49) (.n 89 (.n 93 (.n 91 (.s 2 89) (.s 3 88)
  (.n 6 (.n 38 (.s 6 38) (.s 1 38) (.n 78 (.n 11 (.s 11 78) (.n 15 (.s 15 78) (.n 84 (.s 6 78) (.n
  83 (.s 6 83) (.s 1 83) (.n 12 (.s 6 6) (.s 1 11) (.n 35 (.s 35 43) (.n 51 (.n 7 (.s 7 44) (.n 22
  (.s 22 22) (.s 7 15) (.n 50 (.s 6 44) (.s 11 39) (.n 10 (.n 33 (.s 10 33) (.n 48 (.n 66 (.n 56
  (.s 10 56) (.n 41 (.s 2 41) (.s 15 41) (.n 14 (.n 29 (.s 14 29) (.n 62 (.s 14 48) (.s 29 33) (.g
  4 22 4)) (.g 22 29 4)) (.s 1 14) (.g 14 41 4))) (.g 8 12 4)) (.s 33 33) (.g 8 22 4)) (.s 15 33)
  (.g 4 8 4)) (.g 22 33 4)) (.s 1 10) (.g 4 10 4)))) (.g 8 12 7)) (.s 35 51) (.g 4 51 4)) (.g 12
  35 4)))) (.g 4 8 8)) (.g 4 15 8)) (.g 4 11 8)) (.s 39 39) (.g 4 38 4))) (.s 1 5) (.g 6 49 4)))
  (.s 5 88) (.g 8 49 4)) (.s 1 88) (.g 4 49 4))) (.s 39 47) (.g 4 47 4)) (.n 83 (.n 81 (.s 2 81)
  (.s 5 81) (.n 6 (.n 12 (.s 6 6) (.n 7 (.n 9 (.s 2 7) (.s 3 9) (.g 9 42 4)) (.s 5 7) (.g 7 8 8))
  (.g 12 39 4)) (.s 1 5) (.g 6 39 4))) (.s 3 83) (.g 8 39 4))

def tree11_94_19 : Tree :=
  .n 43 (.n 86 (.s 43 43) (.n 87 (.s 43 44) (.s 1 86) tree11_94_18) (.g 8 42 4)) (.n 48 (.n 86 (.n
  84 (.s 2 84) (.n 46 (.s 2 44) (.s 3 43) (.n 6 (.n 80 (.s 6 80) (.n 38 (.s 6 38) (.s 5 38) (.n 37
  (.n 81 (.s 37 44) (.s 1 80) (.n 41 (.n 85 (.s 37 48) (.s 1 84) (.n 45 (.s 41 45) (.s 43 45) (.g
  4 45 4))) (.s 41 43) (.g 4 41 4))) (.s 37 43) (.n 77 (.n 81 (.n 75 (.s 2 75) (.s 5 75) (.n 83
  (.s 2 81) (.s 1 83) (.n 10 (.n 9 (.s 9 77) (.n 52 (.n 87 (.s 6 81) (.s 1 87) (.n 14 (.n 7 (.s 7
  7) (.n 91 (.s 10 81) (.s 3 88) (.n 18 (.n 34 (.s 10 34) (.s 9 34) (.n 16 (.s 2 14) (.s 7 9) (.n
  68 (.s 18 68) (.n 25 (.s 25 52) (.s 25 43) (.n 65 (.n 22 (.s 22 22) (.n 13 (.s 13 52) (.s 9 13)
  (.g 13 34 4)) (.g 22 25 4)) (.s 3 65) (.g 4 25 4))) (.g 16 16 4)))) (.s 9 9) (.g 18 37 4))) (.g
  4 8 7)) (.s 5 9) (.g 14 37 4))) (.s 9 43) (.g 8 8 4)) (.g 9 38 4)) (.s 5 5) (.g 10 37 4)))) (.s
  1 80) (.g 8 37 4)) (.s 3 77) (.g 4 37 4)))) (.g 4 4 8)) (.s 1 5) (.g 4 6 4))) (.g 4 8 8)) (.s 43
  43) (.g 8 42 4)) (.s 5 43) (.g 4 8 4)) (.n 83 (.n 87 (.n 85 (.s 2 83) (.s 3 85) (.n 6 (.n 89 (.s
  2 87) (.s 1 88) (.n 10 (.n 93 (.s 6 87) (.s 5 88) (.n 35 (.n 45 (.s 10 35) (.n 48 (.s 35 48) (.s
  3 45) (.g 4 8 4)) (.g 4 45 4)) (.n 53 (.n 9 (.s 9 44) (.n 14 (.n 30 (.s 14 30) (.s 5 30) (.n 70
  (.n 13 (.s 13 70) (.n 17 (.s 17 53) (.n 12 (.s 2 10) (.s 1 12) (.n 56 (.s 14 56) (.n 16 (.s 2
  14) (.s 1 16) (.n 68 (.s 2 68) (.n 33 (.n 19 (.s 14 19) (.n 37 (.s 33 37) (.s 19 37) (.g 12 37
  4)) (.g 19 30 4)) (.s 33 35) (.g 16 33 4)) (.g 16 16 4))) (.g 8 12 4))) (.g 4 17 8)) (.g 4 13
  8)) (.s 35 35) (.g 4 30 4))) (.s 5 9) (.g 14 43 4)) (.g 4 9 8)) (.s 35 53) (.g 4 53 4)) (.n 22
  (.s 22 22) (.n 11 (.n 17 (.s 6 11) (.s 5 17) (.g 4 17 8)) (.s 11 11) (.g 11 42 4)) (.g 22 35
  4)))) (.s 5 5) (.g 10 43 4))) (.s 1 5) (.g 6 43 4))) (.s 1 87) (.g 8 43 4)) (.s 5 83) (.g 4 43
  4))

def tree11_94_20 : Tree :=
  .n 3 (.n 6 (.s 3 3) (.s 1 5) (.n 46 (.s 2 44) (.n 63 (.n 66 (.s 3 63) (.n 61 (.s 2 61) (.s 5 61)
  (.n 65 (.s 2 63) (.s 1 65) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 21 25) (.g 4 25 4)) (.g
  4 21 4)) (.s 23 23) (.g 6 23 4)))) (.g 6 6 6)) (.n 62 (.n 64 (.s 2 62) (.s 1 63) (.g 4 6 6)) (.s
  1 62) (.g 4 4 6)) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 21 25) (.n 67 (.s 23 44) (.s 21
  46) (.g 6 25 4))) (.g 6 21 4)) (.s 23 23) (.g 4 23 4))) (.g 4 6 4))) (.n 88 (.s 44 44) (.n 42
  (.s 2 42) (.n 46 (.s 2 44) (.s 42 46) (.n 6 (.n 8 (.s 2 6) (.s 3 5) (.n 84 tree11_94_17 (.s 42
  42) (.g 4 8 8))) (.s 1 5) (.g 4 6 4))) (.n 8 (.n 6 (.s 2 6) (.s 1 5) (.n 46 (.s 2 44) (.n 10 (.s
  2 8) (.s 5 5) (.n 52 (.s 8 44) (.n 11 (.n 55 (.s 11 44) (.s 3 52) (.n 9 (.s 2 9) (.n 13 (.s 2
  11) (.n 16 (.s 8 8) (.s 3 13) (.n 22 (.s 11 11) (.s 9 13) (.n 92 (.n 48 (.s 44 48) (.n 94 (.s 2
  92) (.s 46 48) (.g 16 42 4)) (.g 6 6 4)) (.s 46 46) (.g 16 22 6)))) (.g 6 13 4)) (.g 9 10 4)))
  (.n 16 (.s 8 8) (.s 5 11) (.n 22 (.s 22 22) (.s 11 11) (.n 92 (.n 48 (.s 44 48) (.n 94 (.s 2 92)
  (.s 46 48) (.g 16 42 4)) (.g 6 6 4)) (.s 46 46) (.g 16 22 6)))) (.n 51 (.n 53 (.s 2 51) (.s 1
  52) (.g 6 11 4)) (.s 1 51) (.g 4 11 4))) (.g 6 10 4))) (.g 4 6 4))) (.s 3 5) tree11_94_19)) (.n
  8 (.n 6 (.s 2 6) (.s 1 5) (.n 10 (.s 2 8) (.s 5 5) (.n 52 (.s 8 44) (.n 26 (.n 24 (.s 2 24) (.n
  28 (.s 2 26) (.s 24 28) (.g 6 28 6)) (.g 10 24 6)) (.s 26 26) (.g 26 26 4)) (.g 6 10 4)))) (.s 3
  5) (.g 8 8 8))) (.n 42 (.s 2 42) (.n 43 (.n 41 (.s 2 41) (.s 1 41) (.n 10 (.n 33 (.s 10 33) (.n
  34 (.s 10 34) (.s 1 33) (.g 3 4 3)) (.g 3 3 3)) (.s 5 5) (.g 4 10 3))) (.s 1 42) (.g 3 4 4)) (.g
  3 3 4))

def tree11_94_21 : Tree :=
  .n 33 (.n 11 (.s 11 33) (.n 22 (.s 22 22) (.s 11 11) (.n 35 (.s 2 33) (.n 46 (.s 2 44) (.s 11
  35) (.n 77 (.s 33 44) (.n 86 (.n 53 (.s 33 53) (.n 62 (.n 42 (.s 2 42) (.s 11 42) (.n 29 (.s 29
  33) (.n 6 (.n 38 (.s 6 38) (.s 9 29) (.g 1 1 4)) (.s 6 29) (.g 4 6 4)) (.g 4 29 1))) (.s 9 53)
  (.g 4 22 4)) (.g 22 22 1)) (.s 9 77) (.g 4 46 4)) (.g 22 46 1))) (.g 4 22 1))) (.g 1 1 1)) (.n
  42 (.s 2 42) (.s 9 33) (.n 6 (.n 3 (.s 3 3) (.n 38 (.s 6 38) (.n 5 (.n 41 (.n 11 (.s 5 6) (.n 82
  (.s 41 41) (.n 14 (.n 79 (.n 93 (.s 14 79) (.s 11 82) (.g 42 42 1)) (.s 3 79) (.g 1 42 4)) (.s 3
  11) (.g 1 4 1)) (.g 4 42 4)) (.g 1 1 1)) (.s 3 38) (.g 1 4 4)) (.s 5 33) (.g 1 5 4)) (.g 1 1 4))
  (.g 3 3 4)) (.n 3 (.n 5 (.s 2 3) (.n 11 (.n 14 (.s 3 11) (.s 5 9) (.g 1 4 1)) (.s 5 6) (.g 1 1
  1)) (.g 1 5 4)) (.s 3 3) (.g 3 3 4)) (.n 46 (.s 2 44) (.n 55 (.n 11 (.s 11 44) (.n 57 (.s 2 55)
  (.s 11 46) (.g 6 42 1)) (.g 1 1 1)) (.s 9 46) (.g 4 42 1)) (.g 4 6 4)))) (.n 46 (.s 2 44) (.n 23
  (.n 3 (.n 20 (.s 3 20) (.n 11 (.n 12 (.s 11 12) (.n 14 (.s 3 11) (.n 26 (.s 3 23) (.s 12 14) (.n
  66 (.n 88 (.s 44 44) (.n 68 (.s 2 66) (.s 20 68) (.g 26 33 1)) (.g 26 26 4)) (.s 20 46) (.g 4 26
  4))) (.g 1 4 1)) (.g 12 12 1)) (.s 9 11) (.g 1 1 1)) (.g 4 20 1)) (.n 12 (.n 11 (.s 11 12) (.n
  14 (.s 2 12) (.s 3 11) (.g 1 4 1)) (.g 1 1 1)) (.s 3 9) (.g 12 12 1)) (.g 3 3 3)) (.s 23 23) (.g
  1 23 1)) (.g 4 33 1))

def tree11_94_22 : Tree :=
  .n 1 (.s 1 1) (.n 5 (.n 3 (.s 2 3) (.n 49 (.s 5 44) (.n 46 (.s 2 44) (.s 3 46) (.n 6 (.n 50 (.s
  6 44) (.s 1 49) (.n 7 (.s 2 5) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 4)) (.g 7 7 4))) (.s 3 3) (.g 4
  6 4))) tree11_94_16) (.n 42 (.s 2 42) (.n 43 (.n 41 (.s 2 41) (.s 1 41) (.n 7 (.s 2 5) (.n 10
  (.s 5 5) (.n 11 (.n 49 (.s 5 44) (.s 7 42) (.n 9 (.s 2 9) (.s 1 9) (.g 4 9 4))) (.s 1 10) (.g 3
  11 3)) (.g 4 10 3)) (.g 7 7 3))) (.s 1 42) (.g 3 4 4)) (.g 3 3 4))) tree11_94_20 (.n 46 (.s 2
  44) (.n 45 (.n 47 (.s 2 45) (.s 1 46) (.n 88 (.s 44 44) (.n 87 (.n 42 (.s 2 42) (.s 42 46) (.n
  89 (.s 2 87) (.s 1 88) (.n 22 (.s 22 22) (.n 11 (.n 9 (.s 2 9) (.n 55 (.s 11 44) (.s 9 46) (.g 5
  5 5)) (.g 4 4 9)) (.s 11 11) (.g 11 42 4)) (.g 22 22 5)))) (.s 1 87) (.g 4 47 4)) (.g 5 47 4)))
  (.s 1 45) (.g 4 5 4)) (.g 5 5 4))) (.n 9 (.n 11 (.s 2 9) (.n 22 (.s 22 22) (.s 11 11) (.n 35 (.s
  9 35) (.n 53 (.s 9 44) (.n 18 (.s 9 9) (.s 18 35) (.n 88 (.s 44 44) (.s 35 53) (.n 7 (.s 2 7)
  (.n 14 (.n 28 (.s 14 14) (.s 7 28) (.g 1 18 1)) (.s 7 7) (.g 1 4 1)) (.g 7 18 7)))) (.g 22 22
  1)) (.g 4 22 1))) (.g 1 1 1)) tree11_94_21 (.n 22 (.s 22 22) (.n 46 (.s 2 44) (.n 11 (.n 3 (.n
  14 (.s 3 11) (.n 41 (.s 3 41) (.n 19 (.n 27 (.n 17 (.s 2 17) (.n 38 (.s 11 27) (.n 8 (.s 3 8)
  (.s 8 14) (.n 21 (.s 2 19) (.s 17 21) (.g 4 8 1))) (.g 1 1 4)) (.g 4 4 1)) (.s 14 27) (.g 9 9
  1)) (.s 19 22) (.g 1 9 1)) (.g 1 4 4)) (.g 1 4 1)) (.n 19 (.n 49 (.n 17 (.s 2 17) (.n 38 (.s 11
  38) (.n 14 (.n 25 (.s 11 14) (.s 3 22) (.n 8 (.s 8 11) (.s 8 38) (.g 8 8 1))) (.s 3 14) (.g 1 4
  1)) (.g 1 1 4)) (.g 4 4 1)) (.s 3 46) (.g 4 9 4)) (.s 3 19) (.g 1 9 1)) (.n 13 (.s 2 11) (.n 33
  (.s 11 33) (.s 13 33) (.g 3 3 3)) (.g 1 3 1))) (.s 11 11) (.g 1 1 1)) (.g 1 9 4)) (.g 4 9 1)))

def tree11_94_23 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.n 6 (.n 9 (.n 83 (.s 2 83) (.s 3 83) (.n 7 (.s 2 5) (.s 3
  7) (.n 20 (.n 8 (.s 2 6) (.n 16 (.n 11 (.s 2 9) (.s 1 10) (.n 36 (.s 16 20) (.s 8 36) (.g 11 36
  4))) (.s 8 8) (.g 4 16 7)) (.g 4 7 8)) (.s 10 10) (.g 4 20 7)))) (.s 1 9) (.g 9 42 4)) (.s 3 3)
  (.g 6 45 4)) (.g 10 41 4)) (.g 3 3 4)) (.n 6 (.n 10 (.n 81 (.n 3 (.s 3 3) (.n 47 (.n 49 (.s 2
  47) (.s 5 44) (.n 89 (.n 91 (.s 2 89) (.s 5 86) (.n 8 (.s 2 6) (.s 3 5) (.n 88 (.n 7 (.s 7 81)
  (.n 82 (.s 6 82) (.n 14 (.n 51 (.n 83 (.s 2 81) (.s 1 82) (.n 39 (.n 12 (.s 2 10) (.s 5 7) (.n
  37 (.s 2 37) (.s 7 37) (.n 77 (.n 11 (.s 11 77) (.n 18 (.n 9 (.s 9 9) (.n 35 (.n 38 (.s 38 39)
  (.s 38 44) (.n 17 (.s 17 18) (.n 78 (.s 10 78) (.n 75 (.s 2 75) (.s 3 75) (.n 27 (.n 13 (.s 13
  14) (.n 31 (.n 33 (.s 2 31) (.s 11 33) (.n 22 (.n 73 (.s 22 51) (.s 5 73) (.g 4 33 4)) (.s 5 17)
  (.g 22 33 4))) (.s 13 31) (.g 8 31 4)) (.g 13 38 4)) (.s 17 27) (.g 12 27 4))) (.g 4 38 4)) (.g
  17 38 4))) (.s 9 35) (.g 12 35 4)) (.g 4 9 4)) (.s 7 11) (.g 18 37 4)) (.g 4 11 8)) (.s 5 77)
  (.g 4 37 4)))) (.s 5 39) (.g 8 39 4))) (.s 7 44) (.g 4 51 4)) (.s 7 7) (.g 14 41 4)) (.g 4 42
  4)) (.g 7 8 8)) (.s 44 44) (.g 8 8 8)))) (.s 3 86) (.g 4 49 4))) (.s 3 44) (.g 4 47 4)) (.g 3 3
  4)) (.s 5 81) (.g 4 41 4)) (.s 5 5) (.g 10 41 4)) (.s 1 5) (.g 6 45 4)) (.g 4 5 4)

def tree11_94_24 : Tree :=
  .n 8 (.n 3 (.n 5 (.s 2 3) (.n 6 (.s 2 6) (.s 1 5) (.n 16 (.s 8 8) (.n 28 (.n 25 (.s 3 25) (.n 26
  (.s 2 26) (.s 1 25) (.g 6 26 6)) (.g 25 25 4)) (.s 16 28) (.g 4 28 6)) (.g 16 16 6))) (.g 4 5
  4)) (.n 6 (.s 2 6) (.s 3 3) (.n 16 (.s 8 8) (.n 28 (.n 26 (.s 2 26) (.n 25 (.n 15 (.s 15 28) (.s
  1 15) (.n 17 (.s 8 17) (.s 1 16) (.g 15 17 6))) (.s 1 25) (.g 25 25 4)) (.g 6 26 6)) (.s 16 28)
  (.g 4 28 6)) (.g 16 16 6))) (.n 6 (.s 2 6) (.n 5 (.n 7 (.s 2 5) (.s 1 6) (.g 7 7 3)) (.s 1 5)
  (.g 4 5 4)) (.g 3 6 4))) (.n 9 (.n 7 (.s 2 7) (.s 1 7) (.n 16 (.n 88 (.n 25 (.s 9 16) (.n 19 (.n
  50 (.n 3 (.s 3 16) (.n 5 (.n 52 (.s 2 50) (.s 8 44) (.n 17 (.s 2 17) (.s 8 17) (.n 6 (.n 94 (.s
  6 88) (.n 12 (.s 6 6) (.n 24 (.s 5 19) (.s 1 24) (.n 91 (.n 85 (.s 6 85) (.n 77 (.n 71 (.s 6 71)
  (.n 70 (.n 64 (.s 6 64) (.n 67 (.n 69 (.s 2 67) (.s 25 44) (.n 11 (.s 2 9) (.s 1 11) (.n 22 (.s
  6 16) (.s 3 22) (.g 11 22 4)))) (.s 3 64) (.g 7 24 4)) (.g 4 24 4)) (.s 1 70) (.g 17 17 4)) (.g
  4 4 7)) (.s 8 77) (.g 17 24 4)) (.g 4 45 4)) (.s 3 91) (.g 4 24 7))) (.g 4 12 4)) (.g 17 41 4))
  (.s 3 3) (.g 6 17 7)))) (.s 3 5) (.g 4 5 4)) (.g 7 7 3)) (.s 25 25) (.g 7 7 4)) (.s 19 25) (.g 4
  19 7)) (.g 25 25 4)) (.s 44 44) (.g 7 45 4)) (.s 8 8) (.g 7 16 7))) (.s 1 8) (.g 9 41 4)) (.n 88
  (.n 50 (.n 7 (.s 7 43) (.n 25 (.s 25 25) (.n 48 (.s 2 48) (.n 52 (.s 2 50) (.n 6 (.n 37 (.s 6
  37) (.s 7 37) (.n 77 (.n 27 (.s 27 50) (.s 25 27) (.n 23 (.n 71 (.s 6 71) (.n 46 (.s 23 23) (.s
  25 46) (.g 4 46 4)) (.g 8 27 4)) (.s 23 25) (.g 23 27 4))) (.s 25 52) (.g 4 37 4))) (.s 1 6) (.g
  6 8 8)) (.g 8 8 4)) (.g 4 8 4)) (.g 25 25 4)) (.g 7 7 8)) (.n 6 (.n 25 (.n 49 (.s 6 43) (.s 1
  49) (.n 94 (.s 6 88) (.s 44 50) (.n 18 (.s 18 25) (.n 9 (.n 7 (.s 2 7) (.n 11 (.s 2 9) (.s 7 11)
  (.g 11 11 8)) (.g 7 7 8)) (.s 9 9) (.g 4 9 4)) (.g 4 18 8)))) (.s 25 25) (.g 25 25 4)) (.s 6 44)
  (.g 6 8 8)) (.n 90 (.s 2 88) (.n 46 (.n 89 (.s 43 46) (.s 1 89) (.g 8 45 4)) (.s 44 46) (.g 4 46
  4)) (.g 4 50 4))) (.s 44 44) (.g 8 8 8))

def tree11_94_25 : Tree :=
  .n 19 (.n 3 (.s 3 19) (.n 83 (.s 19 64) (.n 84 (.n 21 (.s 2 19) (.s 1 20) (.n 45 (.s 19 45) (.s
  1 44) (.n 86 (.s 2 84) (.s 3 83) (.n 82 (.s 2 82) (.s 1 82) (.n 6 (.n 23 (.n 25 (.s 2 23) (.n 61
  (.s 23 61) (.n 5 (.n 7 (.s 2 5) (.n 62 (.s 2 62) (.s 1 61) (.n 13 (.s 6 13) (.s 7 13) (.g 13 13
  4))) (.g 7 43 4)) (.s 5 20) (.g 4 5 4)) (.g 4 21 4)) (.g 21 25 4)) (.s 3 20) (.g 23 23 4)) (.s 3
  3) (.g 4 24 6)))))) (.s 1 83) (.g 24 24 4)) (.g 4 43 4)) (.g 3 4 4)) (.s 1 19) (.n 10 (.n 74 (.s
  10 64) (.n 54 (.s 10 54) (.s 20 54) (.n 94 (.n 84 (.s 10 84) (.n 83 (.n 30 (.s 30 64) (.s 30 44)
  (.n 85 (.s 2 83) (.s 1 84) (.g 19 30 4))) (.s 1 83) (.g 4 43 4)) (.g 24 24 4)) (.s 20 74) (.g 4
  54 4))) (.g 19 19 4)) (.s 10 10) (.n 6 (.n 70 (.s 6 64) (.n 50 (.n 56 (.s 6 50) (.n 12 (.s 6 6)
  (.s 12 44) (.n 52 (.s 2 50) (.n 72 (.s 22 50) (.s 20 52) (.g 12 24 4)) (.g 4 12 4))) (.g 10 10
  4)) (.s 20 50) (.g 4 10 4)) (.g 10 24 4)) (.n 3 (.n 50 (.n 5 (.s 2 3) (.s 1 5) (.n 45 (.n 88 (.n
  53 (.s 3 50) (.n 54 (.n 73 (.n 51 (.s 3 51) (.n 70 (.s 3 70) (.n 47 (.s 2 45) (.s 6 47) (.n 7
  (.n 52 (.s 2 50) (.s 1 51) (.n 11 (.s 11 11) (.n 9 (.s 2 7) (.s 9 11) (.n 90 (.s 2 88) (.s 20
  70) (.g 4 5 9))) (.g 5 11 4))) (.s 1 6) (.g 4 7 4))) (.g 10 24 4)) (.g 5 10 4)) (.s 20 53) (.g 4
  24 5)) (.s 1 53) (.g 4 5 5)) (.g 4 4 5)) (.s 44 44) (.g 19 24 5)) (.s 1 44) (.g 4 5 4))) (.s 6
  44) (.g 4 10 4)) (.s 3 3) (.g 3 4 4)) (.n 62 (.s 2 62) (.n 61 (.n 3 (.s 3 61) (.n 59 (.s 2 59)
  (.s 3 59) (.g 4 19 4)) (.g 6 10 3)) (.s 1 61) (.g 6 19 4)) (.g 4 4 6))))

def tree11_94_26 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.s 12 12) (.n 68 (.n 26 (.n 52 (.s 26 26) (.n 48 (.s 22 26)
  (.s 24 24) (.n 8 (.s 2 6) (.s 8 44) (.g 4 8 4))) (.g 4 12 4)) (.n 52 (.n 70 (.s 2 68) (.s 26 44)
  (.n 30 (.s 22 30) (.n 14 (.n 50 (.s 2 50) (.s 24 26) (.n 7 (.s 7 7) (.n 10 (.n 17 (.n 5 (.s 5 5)
  (.n 74 (.s 6 68) (.s 30 44) (.n 19 (.s 2 17) (.s 5 19) (.g 19 19 4))) (.g 5 20 5)) (.s 7 17) (.g
  17 17 4)) (.s 3 7) (.g 4 10 4)) (.g 7 7 4))) (.s 14 30) (.g 14 20 4)) (.g 4 30 4))) (.s 26 26)
  (.g 4 12 4)) (.n 88 (.n 66 (.s 2 66) (.n 74 (.s 6 68) (.n 90 (.s 2 88) (.s 24 66) (.n 50 (.n 28
  (.s 6 22) (.n 52 (.s 2 50) (.s 24 28) (.g 4 12 4)) (.g 26 28 4)) (.s 24 50) (.g 4 50 4))) (.g 12
  26 4)) (.g 4 26 4)) (.s 44 44) (.g 26 26 4))) (.s 24 44) (.g 12 20 4))) (.g 3 4 4)) (.n 3 (.n 5
  (.s 2 3) (.s 1 5) (.n 45 (.n 25 (.s 3 22) (.s 1 24) (.n 90 (.s 45 45) (.n 46 (.n 84 (.n 92 (.s
  46 46) (.n 86 (.s 2 84) (.s 6 86) (.g 25 25 4)) (.g 4 43 5)) (.s 6 84) (.g 5 43 4)) (.s 44 46)
  (.g 5 5 4)) (.g 20 25 5))) (.s 1 44) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 48 (.n 46 (.s 2 46)
  (.n 70 (.s 22 48) (.s 24 46) (.n 12 (.n 10 (.s 2 10) (.n 14 (.s 2 12) (.s 10 14) (.g 14 20 4))
  (.g 6 10 6)) (.s 12 12) (.g 4 12 6))) (.g 4 6 4)) (.s 24 24) (.g 6 6 4))

def tree11_94_27 : Tree :=
  .n 46 (.n 48 (.s 2 46) (.n 52 (.s 6 46) (.n 68 (.s 22 46) (.n 92 (.s 46 46) (.s 44 48) (.n 16
  (.s 6 16) (.s 16 52) (.g 4 16 8))) (.g 8 24 4)) (.g 8 8 4)) (.g 4 8 4)) (.n 90 (.s 2 88) (.s 44
  46) (.n 10 (.n 11 (.s 11 11) (.n 14 (.n 12 (.s 2 10) (.s 1 11) (.n 92 (.n 9 (.s 9 83) (.n 16 (.s
  2 14) (.s 5 11) (.n 15 (.n 30 (.s 15 15) (.n 68 (.s 15 68) (.n 60 (.n 38 (.s 22 38) (.s 30 38)
  (.g 16 38 4)) (.s 30 30) (.g 4 20 4)) (.g 8 24 4)) (.g 24 30 4)) (.n 30 (.n 52 (.s 22 30) (.n 60
  (.s 30 30) (.n 61 (.s 22 61) (.s 1 60) (.n 53 (.s 30 53) (.s 1 52) (.n 93 (.s 10 83) (.n 84 (.n
  42 (.s 42 42) (.n 21 (.n 27 (.s 6 21) (.s 15 27) (.g 27 27 4)) (.s 21 21) (.g 4 21 4)) (.g 12 42
  4)) (.s 9 84) (.g 24 24 4)) (.g 4 53 4)))) (.g 4 20 4)) (.g 4 12 4)) (.s 15 15) (.g 24 30 4))
  (.n 94 (.s 2 92) (.n 48 (.n 50 (.s 2 48) (.s 44 50) (.g 4 50 4)) (.s 46 48) (.g 4 8 4)) (.g 15
  43 4)))) (.g 9 9 8)) (.s 46 46) (.g 8 12 8))) (.s 3 11) (.g 4 14 8)) (.g 11 43 4)) (.s 5 5) (.g
  8 10 8))) (.n 86 (.s 2 86) (.n 90 (.s 2 88) (.n 87 (.n 81 (.s 2 81) (.s 5 81) (.n 85 (.s 2 83)
  (.s 1 85) (.n 89 (.s 2 87) (.s 1 89) (.n 93 (.s 6 87) (.s 3 90) (.n 11 (.s 11 11) (.n 14 (.n 33
  (.n 7 (.s 7 7) (.n 37 (.n 39 (.s 2 37) (.s 5 39) (.n 18 (.n 79 (.n 9 (.s 9 9) (.n 53 (.n 42 (.s
  37 42) (.s 42 44) (.n 82 (.s 6 82) (.n 35 (.s 2 33) (.s 9 35) (.n 75 (.s 22 53) (.s 7 75) (.g 4
  35 4))) (.g 4 42 4))) (.s 9 44) (.g 4 53 4)) (.g 4 9 8)) (.s 7 79) (.g 4 39 4)) (.s 7 11) (.g 18
  39 4))) (.s 7 37) (.g 8 37 4)) (.g 7 46 4)) (.s 11 33) (.g 20 33 4)) (.s 3 11) (.g 14 43 4)) (.g
  11 46 4)))))) (.s 1 86) (.g 8 43 4)) (.g 8 46 4)) (.g 4 46 4))

def tree11_94_28 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 5 (.n 88 (.s 5 83) (.s 44 44) (.n 8 (.s 2 6) (.n 7 (.s 2 5) (.s 1 7) (.n
  45 (.n 47 (.s 2 45) (.s 3 44) (.g 4 7 4)) (.s 1 44) (.g 7 45 4))) (.g 8 8 8))) (.n 8 (.s 2 6)
  (.s 3 5) (.n 88 tree11_94_27 (.s 44 44) (.g 8 8 8))) (.n 61 (.s 22 61) (.n 60 (.n 54 (.s 6 54)
  (.n 53 (.n 55 (.s 2 53) (.s 1 54) (.g 5 5 5)) (.s 1 53) (.g 4 4 5)) (.g 4 5 5)) (.s 1 60) (.g 4
  20 4)) (.g 5 20 4))) (.g 3 4 4)) (.n 3 (.n 80 (.s 3 80) (.n 5 (.s 2 3) (.s 1 5) (.n 74 (.n 61
  (.s 22 61) (.n 76 (.s 2 74) (.n 55 (.n 70 (.n 53 (.s 2 53) (.n 92 (.s 22 70) (.n 54 (.n 46 (.n
  81 (.s 2 81) (.s 1 80) (.n 8 (.s 8 46) (.s 8 53) (.g 4 5 8))) (.s 46 46) (.g 5 5 4)) (.s 1 53)
  (.g 4 5 5)) (.g 4 43 5)) (.g 4 4 5)) (.s 6 70) (.g 5 20 5)) (.s 6 55) (.g 5 5 5)) (.g 20 20 4))
  (.g 5 20 4)) (.s 6 74) (.g 5 24 5))) (.g 20 24 4)) (.s 3 3) (.g 3 4 4)) (.n 85 (.s 2 83) (.n 84
  (.n 82 (.s 2 82) (.n 3 (.n 86 (.s 2 84) (.s 1 85) (.n 25 (.s 3 22) (.n 26 (.n 60 (.n 28 (.s 2
  26) (.n 48 (.s 22 26) (.n 16 (.n 76 (.s 16 60) (.s 28 48) (.g 20 20 4)) (.s 16 28) (.g 16 16 6))
  (.g 6 6 4)) (.g 4 28 6)) (.s 25 60) (.g 4 20 4)) (.s 1 25) (.g 24 26 4)) (.g 25 25 4))) (.s 3
  82) (.g 3 4 4)) (.g 4 24 6)) (.s 1 84) (.g 24 24 4)) (.g 6 43 4))

def tree11_94_29 : Tree :=
  .n 82 (.n 80 (.s 2 80) (.n 6 (.s 6 82) (.s 1 5) (.n 85 (.n 3 (.s 3 82) (.n 83 (.s 2 83) (.s 3
  80) (.g 4 43 4)) (.g 3 4 4)) (.s 5 80) (.g 6 43 4))) (.g 22 22 4)) (.n 83 (.n 81 (.s 2 81) (.s 1
  81) (.n 41 (.n 39 (.s 2 39) (.s 5 39) (.n 6 (.n 3 (.s 3 3) (.n 79 (.n 8 (.s 2 6) (.s 3 5) (.n 47
  (.s 6 41) (.s 3 44) (.n 85 (.s 2 83) (.s 3 82) (.n 10 (.n 9 (.s 9 79) (.n 91 (.n 38 (.s 38 41)
  (.s 38 44) (.n 12 (.s 2 10) (.s 3 9) (.n 86 (.s 2 86) (.n 35 (.s 6 35) (.s 9 35) (.n 14 (.n 93
  (.s 2 91) (.n 7 (.s 7 7) (.s 7 86) (.g 4 7 4)) (.g 22 35 4)) (.s 5 9) (.g 14 35 4))) (.g 12 38
  4)))) (.s 9 82) (.g 8 47 4)) (.g 4 9 8)) (.s 5 5) (.g 10 39 4))))) (.s 3 79) (.g 4 39 4)) (.g 3
  4 4)) (.s 1 5) (.g 6 39 4))) (.s 41 41) (.g 4 41 4))) (.s 1 82) (.g 4 43 4)) (.n 6 (.n 3 (.s 3
  3) (.n 8 (.s 2 6) (.s 3 5) (.n 25 (.n 23 (.s 2 23) (.n 24 (.n 48 (.s 24 24) (.n 18 (.s 6 18) (.s
  5 18) (.n 28 (.n 94 (.s 6 88) (.n 52 (.s 24 28) (.n 42 (.n 84 (.s 42 42) (.n 87 (.n 49 (.s 24
  25) (.s 1 48) (.n 89 (.s 2 87) (.s 5 84) (.g 4 49 4))) (.s 3 84) (.g 8 43 4)) (.g 4 8 8)) (.s 42
  52) (.g 4 42 4)) (.g 8 8 4)) (.g 4 18 8)) (.s 5 23) (.g 18 28 4))) (.g 4 8 4)) (.s 1 23) (.g 22
  24 4)) (.g 23 23 4)) (.n 24 (.n 48 (.s 24 24) (.n 26 (.s 2 24) (.s 1 25) (.n 20 (.n 10 (.s 10
  10) (.s 5 5) (.n 50 (.n 86 (.s 2 86) (.n 38 (.s 38 50) (.s 38 48) (.g 8 38 4)) (.g 4 10 8)) (.s
  25 25) (.g 4 10 4))) (.s 5 20) (.g 20 26 4))) (.g 4 8 4)) (.s 1 24) (.g 22 24 4)) (.n 86 (.s 2
  86) (.n 42 (.n 21 (.s 21 21) (.n 23 (.n 65 (.s 23 42) (.s 21 44) (.g 4 25 4)) (.s 21 23) (.g 23
  23 4)) (.g 21 25 4)) (.s 42 44) (.g 4 42 4)) (.g 25 25 4)))) (.g 3 4 4)) (.s 1 5) (.g 6 22 6))

def tree11_94_30 : Tree :=
  .n 88 (.n 5 (.n 3 (.s 2 3) (.n 83 (.s 5 83) (.n 80 (.n 86 (.s 2 86) (.s 3 83) (.n 7 (.s 2 5) (.n
  82 (.s 2 80) (.s 1 82) (.n 6 (.n 8 (.s 2 6) (.s 1 7) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 8))) (.s
  1 6) (.g 6 22 6))) (.g 7 43 4))) (.s 3 80) (.g 22 22 4)) (.g 4 43 4)) (.g 3 4 4)) tree11_94_29
  (.n 45 (.n 9 (.n 54 (.s 9 45) (.n 53 (.n 55 (.s 2 53) (.s 1 54) (.g 5 5 5)) (.s 1 53) (.g 4 4
  5)) (.g 4 5 5)) (.n 53 (.n 55 (.s 2 53) (.n 46 (.n 92 (.s 46 46) (.n 8 (.s 8 45) (.s 1 8) (.n 48
  (.s 2 46) (.s 44 48) (.g 4 8 4))) (.g 4 43 5)) (.s 9 46) (.g 5 5 4)) (.g 5 5 5)) (.s 9 44) (.g 4
  4 5)) (.n 90 (.s 2 88) (.n 46 (.n 91 (.s 45 46) (.s 1 90) (.g 5 5 9)) (.s 44 46) (.g 5 5 4)) (.g
  4 5 9))) (.s 1 44) (.g 4 5 4))) (.s 44 44) (.n 6 (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.n 9 (.n 7 (.s 2
  7) (.s 1 7) (.n 45 (.n 47 (.s 2 45) (.s 3 44) (.g 4 7 4)) (.s 1 44) (.g 7 45 4))) (.s 1 8) (.g 9
  43 4)) (.g 8 8 8)) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3) (.s 1 5) (.n 45 (.n 47 (.s 2 45) (.n 48 (.s
  3 45) (.s 1 47) (.g 4 48 4)) (.g 5 47 4)) (.s 1 44) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 82 (.n
  80 (.s 2 80) (.n 3 (.n 85 (.s 3 82) (.n 5 (.s 2 3) (.s 5 80) (.n 84 (.s 2 82) (.s 1 84) (.g 5 43
  4))) (.g 6 43 4)) (.n 83 (.n 41 (.s 41 41) (.s 3 41) (.n 81 (.s 2 81) (.s 1 80) (.g 4 41 4)))
  (.s 3 80) (.g 4 43 4)) (.g 3 4 4)) (.g 22 22 4)) (.n 83 (.n 85 (.s 2 83) (.n 3 (.n 80 (.s 3 80)
  (.n 81 (.s 2 81) (.s 1 80) (.n 5 (.s 2 3) (.s 5 80) (.g 5 22 6))) (.g 22 22 4)) (.s 3 82) (.g 3
  4 4)) (.g 6 43 4)) (.s 1 82) (.g 4 43 4)) (.g 6 22 6)))

def tree11_94_31 : Tree :=
  .n 43 (.n 45 (.s 2 43) (.s 1 44) (.n 41 (.s 2 41) (.n 85 (.n 42 (.s 42 43) (.s 1 41) (.n 3 (.n
  82 (.s 3 82) (.s 41 41) (.g 4 42 4)) (.s 3 41) (.g 3 3 4))) (.s 41 44) (.g 4 45 4)) (.n 86 (.s
  43 43) (.n 85 (.n 42 (.s 42 43) (.s 42 44) (.n 87 (.s 2 85) (.s 1 86) tree11_94_23)) (.s 1 85)
  (.g 4 45 4)) tree11_94_24))) (.s 1 43) (.n 22 (.n 20 (.s 2 20) (.n 24 (.s 2 22) (.s 20 24) (.n
  64 tree11_94_25 (.s 20 44) (.g 4 24 4))) (.n 24 (.s 2 22) tree11_94_26 (.n 83 tree11_94_28 (.n
  84 (.n 82 (.s 2 82) (.s 1 82) (.n 42 (.s 42 42) (.n 86 (.s 2 84) (.s 42 44) (.n 5 (.n 3 (.s 2 3)
  (.n 7 (.s 2 5) (.n 6 (.n 10 (.s 5 5) (.s 3 7) (.n 8 (.s 2 6) (.s 1 7) (.g 4 10 8))) (.s 1 6) (.g
  4 24 6)) (.g 7 43 4)) (.g 3 4 4)) (.n 6 (.n 3 (.s 3 3) (.n 80 (.n 78 (.s 2 78) (.s 5 78) (.n 21
  (.n 23 (.s 2 21) (.n 46 (.n 60 (.n 25 (.s 21 25) (.n 30 (.s 30 30) (.s 5 25) (.g 20 30 4)) (.g
  25 25 4)) (.s 23 60) (.g 4 20 4)) (.s 23 23) (.g 4 46 4)) (.g 23 23 4)) (.s 21 21) (.g 21 21
  4))) (.s 3 80) (.g 20 24 4)) (.g 3 4 4)) (.s 1 5) (.g 4 24 6)) (.n 21 (.n 23 (.s 2 21) (.n 46
  (.n 60 (.n 30 (.s 30 30) (.n 7 (.n 53 (.s 7 46) (.s 23 30) (.g 4 4 5)) (.s 7 23) (.g 7 43 4))
  (.g 20 30 4)) (.s 23 60) (.g 4 20 4)) (.s 23 23) (.g 4 46 4)) (.g 23 23 4)) (.s 21 21) (.g 20 21
  5)))) (.g 4 42 4))) (.s 1 83) (.g 24 24 4)) (.g 4 43 4)))) (.s 22 22) tree11_94_30)

def tree11_94_32 : Tree :=
  .n 11 (.n 22 (.s 11 11) (.s 22 22) (.n 9 (.s 2 9) (.n 35 (.n 53 (.n 18 (.s 18 35) (.s 9 9) (.n
  88 (.s 35 53) (.s 44 44) (.n 51 (.s 2 51) (.n 7 (.n 5 (.s 2 5) (.n 14 (.s 7 7) (.s 5 9) (.g 1 4
  1)) (.g 4 5 1)) (.s 7 44) (.g 7 18 7)) (.g 1 51 4)))) (.s 9 44) (.g 22 22 1)) (.s 9 35) (.g 4 22
  1)) (.g 4 9 1))) (.n 3 (.n 5 (.s 2 3) (.n 6 (.s 3 3) (.s 5 6) (.n 16 (.n 14 (.s 2 14) (.n 19 (.s
  3 16) (.s 5 14) (.g 4 6 1)) (.g 1 4 1)) (.s 5 11) (.g 1 6 1))) (.n 55 (.n 53 (.s 2 53) (.n 42
  (.n 45 (.s 3 42) (.n 6 (.s 3 3) (.n 17 (.n 38 (.s 17 38) (.s 6 38) (.g 1 1 4)) (.s 6 11) (.g 4 4
  1)) (.n 64 (.n 21 (.s 21 21) (.n 66 (.s 2 64) (.s 21 45) (.g 6 6 6)) (.g 6 6 1)) (.s 11 53) (.g
  4 6 6))) (.g 4 5 4)) (.s 11 42) (.g 1 5 4)) (.g 4 4 5)) (.s 11 44) (.g 5 5 5))) (.n 14 (.n 41
  (.n 55 (.s 14 41) (.s 11 44) (.n 6 (.n 8 (.s 2 6) (.s 3 8) (.n 88 (.n 74 (.s 14 74) (.n 77 (.n
  47 (.s 6 41) (.s 3 44) (.n 37 (.n 91 (.s 14 77) (.n 23 (.s 14 23) (.n 17 (.n 34 (.s 17 17) (.s
  11 23) (.g 4 34 1)) (.s 17 74) (.g 4 4 1)) (.g 23 23 1)) (.g 8 47 4)) (.s 37 37) (.g 1 37 1)))
  (.s 3 74) (.g 1 4 8)) (.g 1 1 8)) (.s 44 44) (.g 8 8 8))) (.s 3 3) (.n 16 (.s 2 14) (.n 5 (.n 19
  (.s 5 14) (.s 3 16) (.g 4 6 1)) (.s 5 11) (.g 4 6 5)) (.g 1 6 1)))) (.s 3 41) (.g 1 4 4)) (.s 3
  11) (.g 1 4 1)) (.n 33 (.n 31 (.s 2 31) (.n 13 (.n 42 (.n 15 (.s 2 13) (.n 29 (.s 13 29) (.s 15
  29) (.g 1 1 3)) (.g 3 3 1)) (.s 11 31) (.g 3 3 4)) (.s 13 31) (.g 1 3 1)) (.g 1 3 3)) (.s 11 33)
  (.g 3 3 3))) (.g 1 1 1)

def tree11_94_33 : Tree :=
  .n 64 (.s 10 64) (.n 66 (.n 56 (.s 10 56) (.s 8 56) (.n 1 (.n 5 (.s 1 4) (.n 62 (.s 4 62) (.s 2
  62) (.n 3 (.s 1 3) (.s 2 3) (.n 32 (.n 16 (.s 16 16) (.s 8 8) (.n 13 (.n 59 (.n 23 (.s 10 13)
  (.n 46 (.s 13 46) (.s 23 23) (.g 3 16 3)) (.g 6 23 3)) (.s 5 59) (.g 16 16 3)) (.s 5 8) (.g 13
  16 3))) (.s 32 32) (.g 3 32 3)))) (.g 5 6 5)) (.s 1 1) (.g 1 1 6))) (.s 2 64) (.g 6 6 6)) (.n 5
  (.s 5 5) (.n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 7 (.s 3 4) (.s 2 5) (.n 70 (.s 4 70) (.n 62 (.n 65
  (.s 3 62) (.s 5 65) (.g 1 1 7)) (.s 8 62) (.g 1 7 6)) (.g 1 6 7)))) (.s 2 3) (.n 7 (.n 12 (.n 16
  (.s 4 12) (.s 8 8) (.n 1 (.n 86 (.s 12 74) (.n 13 (.s 1 12) (.s 5 8) (.n 43 (.n 31 (.s 12 31)
  (.n 33 (.s 10 33) (.s 2 31) (.g 3 3 3)) (.g 6 31 3)) (.s 43 43) (.g 3 13 3))) (.g 16 16 6)) (.s
  1 1) (.g 1 6 1))) (.n 17 (.s 7 10) (.s 5 12) (.n 20 (.s 10 10) (.s 8 12) (.g 17 20 3))) (.n 78
  (.s 4 74) (.n 39 (.n 70 (.s 4 70) (.s 8 70) (.n 13 (.n 37 (.s 37 37) (.n 29 (.s 10 29) (.s 8 29)
  (.n 1 (.n 14 (.s 1 13) (.n 73 (.s 1 73) (.s 5 73) (.n 23 (.s 10 13) (.s 14 23) (.g 23 23 3)))
  (.g 14 29 3)) (.s 1 1) (.g 1 1 3))) (.g 6 37 3)) (.s 5 8) (.g 3 13 6))) (.s 39 39) (.g 6 6 3))
  (.g 12 12 6))) (.s 2 5) (.g 3 7 6))) (.g 5 5 6))

def tree11_94_34 : Tree :=
  .n 64 (.n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 16 (.n 19 (.s 3 16) (.n 11 (.n 21 (.s 10 11) (.s 2 19)
  (.g 6 6 1)) (.s 8 11) (.g 1 1 1)) (.g 1 19 6)) (.s 2 14) (.g 1 6 1))) (.n 5 (.s 5 5) (.s 2 3)
  (.n 7 (.n 57 (.s 7 57) (.n 55 (.n 65 (.s 10 55) (.s 8 57) (.g 5 6 6)) (.s 2 55) (.g 5 5 5)) (.g
  6 6 5)) (.s 7 7) (.g 5 6 7))) (.n 60 (.s 4 60) (.n 68 (.s 4 64) (.s 8 60) (.n 7 (.n 11 (.s 4 7)
  (.n 71 (.s 7 64) (.s 11 60) (.n 22 (.n 44 (.s 22 22) (.n 12 (.s 10 12) (.s 2 12) (.n 42 (.s 22
  42) (.s 2 42) (.g 3 12 3))) (.g 3 44 3)) (.s 8 14) (.g 22 22 3))) (.g 3 11 6)) (.s 7 7) (.g 7 7
  6))) (.g 3 3 6))) (.n 66 (.n 56 (.s 10 56) (.s 8 56) (.n 1 (.n 5 (.s 1 4) (.n 62 (.s 4 62) (.s 2
  62) (.n 3 (.s 1 3) (.s 2 3) (.n 32 (.n 36 (.s 4 32) (.n 9 (.s 1 9) (.s 5 9) (.n 38 (.n 16 (.s 16
  16) (.s 2 14) (.n 19 (.s 19 19) (.s 5 14) (.g 16 19 3))) (.s 2 36) (.g 9 38 3))) (.g 3 6 3)) (.s
  32 32) (.g 3 32 3)))) (.g 5 6 5)) (.s 1 1) (.g 1 1 6))) (.s 2 64) (.g 6 6 6)) (.n 1 (.n 5 (.s 1
  4) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n 17 (.s 7 10) (.n 34 (.n 41 (.s 7 34) (.n 33 (.s 1 33) (.s 8
  33) (.g 3 3 3)) (.g 6 41 3)) (.s 17 17) (.g 3 34 3)) (.g 3 17 6)) (.s 2 5) (.g 3 7 6))) (.g 5 5
  6)) (.s 1 1) (.g 1 64 1))

def tree11_94_35 : Tree :=
  .n 41 (.n 47 (.s 6 41) (.n 45 (.s 4 41) (.s 2 45) (.n 82 (.s 41 41) (.n 35 (.s 6 35) (.s 35 47)
  (.n 1 (.n 40 (.s 1 40) (.n 7 (.s 1 6) (.s 2 5) (.n 77 (.n 80 (.n 37 (.s 4 37) (.n 73 (.s 4 73)
  (.n 76 (.s 1 76) (.n 9 (.n 33 (.n 15 (.s 6 9) (.n 42 (.s 1 41) (.s 2 40) (.n 12 (.s 6 6) (.n 39
  (.s 6 33) (.s 2 37) (.n 84 (.s 4 80) (.s 2 82) (.n 14 (.n 22 (.n 18 (.s 4 14) (.n 78 (.s 1 77)
  (.s 2 76) (.n 16 (.s 6 16) (.s 2 16) (.g 16 35 3))) (.g 18 39 3)) (.s 15 22) (.g 22 35 3)) (.s 2
  12) (.g 7 14 7)))) (.g 3 12 3))) (.g 3 15 3)) (.s 33 40) (.g 3 3 3)) (.s 9 73) (.g 9 9 3)) (.g 3
  10 7)) (.g 3 7 7)) (.g 3 7 3)) (.s 2 80) (.g 7 10 7)) (.s 5 77) (.g 7 7 7))) (.g 3 10 3)) (.s 1
  1) (.g 1 35 1))) (.g 10 45 3))) (.g 10 10 3)) (.n 33 (.n 39 (.s 6 33) (.s 2 39) (.n 11 (.n 7 (.s
  4 7) (.s 2 5) (.n 37 (.s 4 33) (.n 44 (.s 11 33) (.n 29 (.s 4 29) (.s 8 29) (.n 85 (.n 22 (.s 11
  11) (.s 22 22) (.n 52 (.s 33 52) (.s 8 44) (.g 3 22 3))) (.s 41 44) (.g 29 29 3))) (.g 7 10 3))
  (.g 3 7 3))) (.n 9 (.n 13 (.s 4 9) (.s 2 11) (.n 1 (.n 43 (.n 47 (.s 4 43) (.n 7 (.s 1 6) (.s 2
  5) (.n 44 (.s 1 43) (.n 49 (.s 6 43) (.s 2 47) (.n 19 (.n 12 (.s 6 6) (.n 53 (.n 52 (.s 1 52)
  (.s 5 47) (.n 82 (.n 83 (.s 1 82) (.n 42 (.s 1 42) (.s 2 42) (.n 72 (.s 19 53) (.s 11 72) (.g 3
  42 3))) (.g 7 49 3)) (.s 41 41) (.g 3 52 3))) (.s 12 41) (.g 13 13 3)) (.g 10 12 3)) (.s 8 11)
  (.g 3 19 3))) (.g 7 10 3))) (.g 10 10 3)) (.s 2 41) (.g 3 13 3)) (.s 1 1) (.g 1 3 1))) (.s 2 9)
  (.g 3 9 3)) (.n 1 (.n 49 (.n 7 (.s 1 6) (.s 2 5) (.n 37 (.s 4 33) (.n 45 (.s 4 45) (.s 8 37) (.g
  7 11 3)) (.g 3 7 3))) (.s 8 41) (.g 11 11 3)) (.s 1 1) (.g 1 1 1)))) (.s 8 33) (.g 3 3 3)) (.n 7
  (.n 11 (.s 4 7) (.n 1 (.s 1 6) (.s 1 1) (.n 13 (.s 6 7) (.s 2 11) (.g 1 3 1))) (.g 3 11 3)) (.s
  2 5) (.g 7 7 3))

def tree11_94_36 : Tree :=
  .n 7 (.s 1 6) (.n 9 (.n 14 (.n 13 (.s 1 13) (.n 18 (.s 4 14) (.n 23 (.s 9 14) (.n 55 (.s 14 55)
  (.n 15 (.s 1 14) (.s 2 13) (.n 3 (.s 1 3) (.n 70 (.s 1 69) (.n 75 (.s 6 69) (.n 20 (.s 6 14) (.s
  2 18) (.n 78 (.s 9 69) (.s 3 75) (.n 28 (.s 14 14) (.n 83 (.s 14 69) (.s 8 75) (.n 17 (.n 11 (.s
  6 11) (.s 2 11) (.n 27 (.n 67 (.n 33 (.s 6 27) (.n 61 (.s 6 61) (.s 28 33) (.g 5 11 5)) (.g 5 33
  5)) (.s 2 65) (.g 11 11 5)) (.s 27 28) (.g 11 27 5))) (.n 19 (.n 38 (.s 19 19) (.s 17 38) (.n 88
  (.s 19 69) (.s 13 75) (.g 5 38 5))) (.s 2 17) (.g 19 19 5)) (.n 16 (.n 21 (.n 72 (.n 85 (.s 16
  69) (.n 25 (.s 4 21) (.s 2 23) (.n 87 (.n 90 (.s 21 69) (.n 27 (.s 6 21) (.s 27 28) (.n 92 (.n
  88 (.s 1 87) (.s 2 88) (.n 26 (.n 36 (.s 36 36) (.s 8 28) (.n 86 (.s 1 86) (.n 91 (.s 1 91) (.n
  93 (.s 1 92) (.s 2 91) (.n 43 (.s 26 43) (.s 43 43) (.g 5 43 5))) (.g 10 36 5)) (.g 5 36 5)))
  (.s 2 26) (.g 17 26 5))) (.s 2 90) (.g 20 27 5))) (.g 20 25 5)) (.s 2 85) (.g 17 25 5))) (.g 20
  20 5)) (.s 2 70) (.g 10 17 5)) (.s 2 21) (.g 17 21 5)) (.s 2 16) (.g 16 17 5)))) (.g 5 28 5))))
  (.g 15 15 5)) (.g 10 15 5)) (.g 3 15 5))) (.g 5 5 5)) (.g 5 23 5)) (.g 10 18 5)) (.g 5 13 5))
  (.s 7 7) (.g 14 14 5)) (.s 2 7) (.g 9 9 5)) (.g 5 5 7)

def tree11_94_37 : Tree :=
  .n 41 (.n 55 (.s 14 41) (.n 82 (.s 41 41) (.s 13 69) (.n 22 (.s 1 21) (.n 32 (.s 11 21) (.n 57
  (.s 16 41) (.s 2 55) (.n 7 (.s 1 6) (.n 63 (.s 14 63) (.s 8 55) (.n 9 (.n 91 (.s 14 77) (.s 22
  69) (.n 23 (.s 9 14) (.s 23 32) (.g 23 23 5))) (.s 2 7) (.g 9 9 5))) (.g 5 7 5))) (.g 5 32 5))
  (.g 15 22 5))) (.g 5 5 5)) (.n 28 (.s 14 14) (.s 13 28) (.n 78 (.s 1 77) (.n 88 (.s 11 77) (.n
  37 (.s 16 21) (.s 37 41) (.n 3 (.s 1 3) (.n 91 (.s 14 77) (.s 3 88) (.n 9 (.n 18 (.s 4 14) (.n
  23 (.s 9 14) (.s 18 23) (.g 23 23 5)) (.g 18 28 5)) (.s 9 69) (.g 9 37 5))) (.g 5 5 3))) (.g 15
  28 5)) (.g 5 28 5))) (.n 3 (.s 1 3) (.n 91 (.s 14 77) (.n 22 (.s 1 21) (.s 22 69) (.n 72 (.n 82
  (.n 89 (.n 75 (.s 14 75) (.n 78 (.s 1 77) (.s 3 75) (.n 7 (.s 1 6) (.n 18 (.s 4 14) (.n 28 (.s
  14 14) (.n 83 (.s 1 82) (.s 8 75) (.n 93 (.s 4 89) (.s 2 91) (.n 20 (.s 1 20) (.s 2 18) (.n 87
  (.n 36 (.s 36 36) (.s 8 28) (.n 12 (.s 1 11) (.n 86 (.s 1 86) (.n 19 (.n 24 (.n 43 (.s 19 24)
  (.s 43 43) (.g 5 43 5)) (.s 12 12) (.g 24 24 5)) (.s 7 12) (.g 19 19 5)) (.g 5 36 5)) (.g 12 36
  5))) (.s 18 69) (.g 20 22 5))))) (.g 5 28 5)) (.g 15 18 5)) (.g 5 10 7))) (.g 15 15 5)) (.s 2
  89) (.g 22 22 5)) (.s 13 69) (.g 15 22 5)) (.s 3 69) (.g 5 22 5))) (.g 5 41 5)) (.g 3 41 3))

def tree11_94_38 : Tree :=
  .n 22 (.s 6 16) (.n 20 (.s 4 16) (.s 2 20) (.n 1 (.n 12 (.s 4 12) (.n 7 (.s 1 6) (.n 15 (.s 1
  15) (.s 7 8) (.n 87 (.n 71 (.s 16 71) (.s 2 69) (.n 81 (.s 6 81) (.s 12 69) (.n 91 (.s 4 87) (.s
  22 69) (.n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9) (.n 31 (.n 14 (.n 23 (.s 9 14) (.n 41 (.n 55 (.s 14
  41) (.n 82 (.s 41 41) (.s 13 69) (.n 32 (.s 1 31) (.s 23 32) (.g 5 32 5))) (.g 5 5 5)) (.s 18
  23) (.g 5 41 5)) (.g 23 23 5)) (.s 2 12) (.n 32 (.s 1 31) (.n 64 (.n 23 (.s 23 64) (.n 55 (.s 9
  55) (.s 23 32) (.g 5 5 5)) (.g 23 23 5)) (.s 32 32) (.g 5 14 5)) (.g 14 32 5))) (.s 13 18) (.g 5
  31 5)) (.g 18 18 5)) (.g 13 13 5)) (.s 2 7) (.g 5 5 9))))) (.n 80 (.n 81 (.s 1 80) (.s 12 69)
  (.n 18 (.n 79 (.s 1 79) (.s 8 79) (.n 14 (.s 4 14) (.s 2 12) (.g 14 20 5))) (.s 18 69) (.g 18 18
  5))) (.s 7 80) (.g 15 20 5)) (.n 32 (.s 16 16) (.n 37 (.n 21 (.s 16 21) (.n 33 (.s 4 33) (.s 12
  21) (.n 9 (.n 3 (.s 1 3) (.n 13 (.s 4 9) (.s 8 13) (.n 29 (.n 91 (.n 25 (.s 4 25) (.s 3 22) (.n
  90 (.s 1 90) (.s 21 69) (.g 20 25 5))) (.s 22 69) (.g 13 33 5)) (.s 3 29) (.g 13 29 5))) (.g 3 3
  3)) (.s 2 7) (.g 9 33 5))) (.g 21 21 5)) (.s 32 37) (.g 5 37 5)) (.g 10 32 5)))) (.g 7 7 7)) (.g
  12 20 5)) (.s 1 1) (.g 1 10 1))) (.g 10 22 5)

def tree11_94_39 : Tree :=
  .n 88 (.n 44 (.s 44 44) (.s 22 22) (.n 94 (.s 1 93) (.n 82 (.s 6 82) (.s 12 82) (.n 32 (.s 16
  16) (.n 87 (.s 1 87) (.s 7 87) (.n 92 (.s 1 92) (.s 2 92) (.n 13 (.s 1 13) (.n 21 (.n 42 (.s 21
  21) (.n 55 (.n 84 (.s 4 84) (.s 42 42) (.n 34 (.s 21 34) (.s 2 32) (.g 5 34 5))) (.s 13 42) (.g
  5 5 5)) (.g 5 42 5)) (.s 8 13) (.g 21 21 5)) (.n 29 (.n 34 (.n 63 (.s 29 34) (.n 68 (.s 34 34)
  (.n 55 (.n 71 (.s 16 55) (.s 3 68) (.g 13 13 5)) (.s 8 55) (.g 5 5 5)) (.g 10 13 5)) (.g 5 13
  5)) (.s 2 32) (.g 13 34 5)) (.s 3 29) (.g 13 29 5))))) (.g 5 32 5))) (.g 5 44 5))) (.n 80 (.n 85
  (.n 90 (.n 66 (.s 14 66) (.s 22 66) (.n 11 (.n 27 (.s 11 16) (.n 71 (.s 9 71) (.s 17 71) (.n 13
  (.s 1 13) (.n 75 (.n 76 (.s 1 75) (.s 12 76) (.n 26 (.n 81 (.s 1 80) (.s 7 81) (.n 18 (.s 1 18)
  (.n 86 (.s 1 85) (.s 2 86) (.n 36 (.n 55 (.s 19 36) (.n 91 (.s 1 90) (.s 3 88) (.n 23 (.s 4 19)
  (.n 41 (.n 65 (.n 60 (.s 19 41) (.n 39 (.s 26 39) (.s 12 27) (.n 89 (.s 1 89) (.n 28 (.s 9 19)
  (.s 27 28) (.n 83 (.n 37 (.s 1 36) (.s 18 37) (.n 87 (.s 4 83) (.s 2 87) (.g 5 37 5))) (.s 23
  60) (.g 10 28 5))) (.g 5 39 5))) (.g 5 10 5)) (.s 23 65) (.g 5 15 5)) (.s 18 23) (.g 5 41 5))
  (.g 23 23 5))) (.g 5 5 5)) (.s 18 18) (.g 5 36 5))) (.g 18 18 5))) (.s 13 13) (.g 5 26 5))) (.s
  13 75) (.g 5 25 5)) (.g 13 13 5))) (.g 5 27 5)) (.s 3 8) (.g 10 11 5))) (.s 2 88) (.g 15 30 5))
  (.s 3 85) (.g 10 30 5)) (.s 8 80) (.g 5 30 5)) (.n 13 (.s 1 13) (.n 18 (.s 1 18) (.n 23 (.s 4
  19) (.n 38 (.s 19 19) (.n 55 (.n 60 (.n 36 (.s 19 36) (.s 2 36) (.n 39 (.s 16 39) (.s 17 22) (.n
  89 (.s 4 89) (.n 86 (.n 61 (.s 1 60) (.s 23 38) (.n 11 (.n 27 (.s 11 16) (.n 65 (.n 71 (.s 6 65)
  (.s 18 71) (.n 21 (.s 21 65) (.s 2 21) (.g 5 21 5))) (.s 27 38) (.g 5 15 5)) (.g 5 27 5)) (.s 2
  11) (.g 5 11 5))) (.s 3 86) (.g 5 36 5)) (.g 5 39 5)))) (.s 22 38) (.g 5 10 5)) (.s 17 38) (.g 5
  5 5)) (.g 5 38 5)) (.g 20 23 5)) (.g 18 25 5)) (.g 13 30 5))

def tree11_94_40 : Tree :=
  .n 93 (.n 77 (.n 16 (.s 16 77) (.s 8 8) (.n 71 (.s 6 71) (.n 81 (.s 4 77) (.n 63 (.s 14 63) (.s
  8 63) (.n 13 (.s 1 13) (.n 79 (.s 14 79) (.s 2 79) (.n 24 (.n 83 (.s 6 77) (.s 2 81) (.n 33 (.s
  9 24) (.n 66 (.n 94 (.s 1 93) (.s 13 81) (.n 38 (.s 14 24) (.s 33 38) (.n 11 (.s 11 66) (.s 2
  11) (.g 11 38 5)))) (.s 33 33) (.g 5 16 5)) (.g 5 33 5))) (.s 12 12) (.g 10 24 5))) (.g 5 13
  5))) (.g 16 20 5)) (.g 10 16 5))) (.n 65 (.n 80 (.n 85 (.n 79 (.s 1 79) (.s 2 77) (.n 24 (.n 89
  (.s 4 85) (.s 12 77) (.n 11 (.n 17 (.s 6 11) (.n 22 (.s 11 11) (.n 55 (.n 94 (.s 1 93) (.s 17
  77) (.n 44 (.s 11 44) (.s 22 22) (.g 5 44 5))) (.s 22 55) (.g 5 5 5)) (.g 22 22 5)) (.g 17 17
  5)) (.s 3 8) (.n 33 (.s 9 24) (.n 66 (.s 1 65) (.s 33 33) (.g 10 11 5)) (.g 11 33 5)))) (.s 12
  12) (.g 10 24 5))) (.s 8 77) (.g 20 20 5)) (.s 3 77) (.g 15 20 5)) (.s 12 65) (.g 5 15 5)) (.n
  16 (.n 7 (.s 1 6) (.n 17 (.s 1 16) (.n 22 (.s 6 16) (.n 19 (.n 25 (.s 6 19) (.s 3 22) (.n 30 (.s
  14 16) (.s 8 22) tree11_94_39)) (.s 2 17) (.g 5 19 5)) (.g 10 22 5)) (.g 15 17 5)) (.g 7 7 7))
  (.s 8 8) (.g 16 16 5))) (.n 85 (.n 81 (.s 4 81) (.s 12 81) (.n 16 (.n 18 (.s 4 14) (.n 26 (.n 91
  (.s 6 85) (.s 2 91) (.n 36 (.n 23 (.s 9 14) (.n 31 (.n 41 (.n 55 (.s 14 41) (.n 32 (.s 1 31) (.s
  23 32) (.n 82 (.s 41 41) (.n 57 (.s 16 41) (.s 2 55) (.n 7 (.s 1 6) (.n 19 (.n 60 (.s 19 41) (.n
  67 (.s 26 41) (.s 7 60) (.n 17 (.s 1 16) (.n 27 (.s 1 26) (.s 27 55) (.n 77 (.s 36 41) (.s 17
  60) (.g 5 27 5))) (.g 5 17 5))) (.g 5 10 5)) (.s 7 12) (.g 5 19 5)) (.g 5 7 5))) (.g 5 32 5)))
  (.g 5 5 5)) (.s 18 23) (.g 5 41 5)) (.s 8 23) (.g 5 31 5)) (.g 23 23 5)) (.s 18 18) (.g 10 36
  5))) (.s 8 18) (.g 10 26 5)) (.g 18 18 5)) (.s 8 8) (.g 16 20 5))) (.s 8 85) (.g 20 20 5)) (.n
  24 (.n 7 (.s 1 6) (.n 28 (.s 4 24) (.n 33 (.s 9 24) (.n 38 (.s 14 24) (.n 19 (.n 43 (.s 19 24)
  (.n 55 (.n 30 (.s 6 24) (.s 2 28) (.n 18 (.s 1 18) (.n 31 (.s 24 31) (.s 2 31) (.n 81 (.n 61 (.s
  6 55) (.s 18 43) (.n 11 (.n 26 (.s 26 55) (.s 2 26) (.n 76 (.n 22 (.s 11 11) (.n 65 (.s 11 65)
  (.s 22 43) (.g 5 15 5)) (.g 22 26 5)) (.s 33 43) (.g 5 26 5))) (.s 3 8) (.g 5 11 5))) (.s 38 43)
  (.g 5 31 5))) (.g 18 30 5))) (.s 12 43) (.g 5 5 5)) (.g 5 43 5)) (.s 7 12) (.g 5 19 5)) (.g 10
  38 5)) (.g 15 33 5)) (.g 20 28 5)) (.g 10 20 7)) (.s 12 12) (.g 24 24 5))

def tree11_94_41 : Tree :=
  .n 69 (.n 65 (.s 4 65) (.n 63 (.s 6 63) (.s 2 63) (.n 73 (.s 4 69) (.s 8 65) (.n 1 tree11_94_36
  (.s 1 1) (.g 1 63 1)))) (.g 10 10 5)) (.n 77 (.n 71 (.s 6 71) (.s 2 69) (.n 16 (.n 61 (.s 16 61)
  (.s 8 61) (.n 1 (.n 14 (.n 13 (.s 1 13) (.n 11 (.n 21 (.n 15 (.s 1 14) (.s 2 13) tree11_94_37)
  (.s 8 13) (.g 5 21 5)) (.s 2 11) (.g 5 11 5)) (.g 13 13 5)) (.n 7 (.s 1 6) (.s 7 7) (.n 83 (.s 6
  77) (.s 14 69) (.g 10 10 7))) (.n 12 (.s 4 12) (.n 73 (.s 4 73) (.n 65 (.n 64 (.s 1 64) (.n 20
  (.s 4 16) (.s 8 12) (.n 75 (.n 85 (.n 79 (.s 4 75) (.n 32 (.s 16 16) (.s 32 32) (.n 91 (.s 6 85)
  (.s 12 79) (.g 14 32 5))) (.g 14 20 5)) (.s 12 73) (.g 20 20 5)) (.s 2 73) (.g 10 20 5))) (.g 5
  14 5)) (.s 8 65) (.g 10 10 5)) (.g 14 14 5)) (.g 12 14 5))) (.s 1 1) (.g 1 61 1))) (.s 8 8) (.g
  10 16 5))) (.s 8 69) (.n 16 tree11_94_38 (.s 8 8) (.g 16 16 5))) (.n 12 (.s 6 6) (.n 14 (.n 20
  (.s 6 14) (.s 8 12) (.n 1 (.n 3 (.s 1 3) (.n 15 (.s 1 14) (.s 3 12) (.n 9 tree11_94_40 (.s 3 9)
  (.g 9 15 5))) (.n 7 (.s 1 6) (.n 19 (.n 33 (.s 14 19) (.n 21 (.n 35 (.s 14 21) (.s 2 33) (.g 3 5
  3)) (.s 12 21) (.g 21 21 3)) (.g 3 3 3)) (.s 7 12) (.g 5 19 5)) (.g 3 3 7))) (.s 1 1) (.g 1 10
  1))) (.s 2 12) (.g 10 14 5)) (.g 12 12 5))

def tree11_94_42 : Tree :=
  .n 1 (.n 65 (.n 66 (.s 1 65) (.n 74 (.n 64 (.s 1 64) (.s 2 64) (.n 5 (.s 1 4) (.n 78 (.s 4 74)
  (.s 8 70) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n 33 (.n 14 (.s 7 7) (.n 40 (.s 7 33) (.n 12 (.n 45
  (.s 12 33) (.s 5 40) (.g 6 45 3)) (.s 2 12) (.g 12 12 6)) (.g 3 10 3)) (.g 10 14 6)) (.s 33 33)
  (.g 3 3 3)) (.s 2 5) (.g 3 7 6)))) (.g 5 5 6))) (.s 8 66) (.g 10 10 6)) (.g 6 6 6)) (.n 5 (.s 1
  4) (.s 5 65) (.n 57 (.n 56 (.s 1 56) (.n 61 (.s 4 57) (.n 64 (.n 69 (.n 58 (.s 1 57) (.s 2 56)
  (.n 3 (.s 1 3) (.n 7 (.s 7 57) (.n 63 (.s 1 63) (.s 2 61) (.n 9 (.n 12 (.s 12 57) (.n 66 (.s 9
  57) (.n 74 (.n 73 (.s 1 73) (.s 3 70) (.n 14 (.n 78 (.s 4 74) (.s 8 70) (.n 28 (.s 14 14) (.s 28
  28) (.g 5 28 5))) (.s 2 12) (.g 14 14 5))) (.s 8 66) (.g 10 10 6)) (.g 6 6 6)) (.g 6 12 5)) (.s
  2 7) (.g 9 9 5))) (.g 6 7 5)) (.g 3 10 5))) (.s 8 61) (.g 5 10 6)) (.s 8 56) (.g 5 5 6)) (.g 6
  10 5)) (.g 5 6 5)) (.s 8 57) (.g 6 6 5))) (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 35 (.n 36
  (.s 1 35) (.n 28 (.n 31 (.s 4 31) (.s 5 31) (.n 7 (.s 7 28) (.s 2 5) (.g 7 31 3))) (.s 8 28) (.g
  10 28 3)) (.g 3 6 3)) (.s 35 35) (.g 3 35 3))) (.g 10 10 5))) (.s 1 1) (.n 16 (.n 20 (.s 4 16)
  (.n 12 (.s 4 12) (.s 8 12) (.n 72 (.n 56 (.s 16 56) (.n 76 (.s 4 72) (.s 20 56) (.g 10 12 6))
  (.g 1 1 6)) (.s 2 70) (.g 6 12 6))) (.g 1 10 1)) (.s 8 8) (.g 1 6 1))

def tree11_94_43 : Tree :=
  .n 44 (.n 43 (.s 1 43) (.n 88 (.s 44 44) (.n 52 (.n 86 (.n 83 (.n 34 (.s 4 34) (.s 9 34) (.n 48
  (.s 4 44) (.s 5 43) (.n 18 (.n 79 (.s 4 79) (.s 9 79) (.n 6 (.s 1 6) (.n 26 (.s 18 26) (.n 15
  (.n 94 (.n 13 (.n 90 (.s 4 86) (.s 2 88) (.n 29 (.s 15 29) (.n 93 (.s 1 93) (.s 5 88) (.n 32 (.n
  37 (.s 1 37) (.s 6 37) (.n 67 (.s 15 52) (.n 17 (.s 1 17) (.s 9 17) (.n 61 (.n 60 (.s 1 60) (.n
  28 (.s 4 28) (.s 2 26) (.n 24 (.n 62 (.s 1 61) (.s 2 60) (.n 12 (.s 1 12) (.s 6 6) (.n 23 (.s 1
  23) (.s 6 23) (.g 12 23 3)))) (.s 2 24) (.g 24 28 3))) (.g 3 60 3)) (.s 6 61) (.g 17 17 3))) (.g
  3 37 3))) (.s 6 26) (.g 32 34 3))) (.g 29 34 3))) (.s 13 13) (.g 8 13 3)) (.s 6 88) (.g 8 14 8))
  (.s 6 9) (.g 3 15 3)) (.g 26 26 3)) (.g 11 14 6))) (.s 9 9) (.g 3 18 3)))) (.s 5 83) (.g 11 45
  3)) (.s 2 86) (.g 14 45 3)) (.s 9 43) (.g 11 14 3)) (.g 8 8 8)) (.g 8 8 3)) (.n 49 (.n 88 (.n 78
  (.s 10 78) (.n 89 (.s 1 88) (.n 39 (.s 1 38) (.s 5 39) (.n 6 (.s 1 6) (.n 15 (.n 42 (.s 4 38)
  (.s 2 42) (.n 12 (.n 53 (.s 4 49) (.s 9 44) (.n 13 (.s 1 12) (.n 23 (.s 15 23) (.n 55 (.n 43 (.s
  12 43) (.n 86 (.n 34 (.s 4 34) (.s 9 34) (.n 87 (.s 1 86) (.s 2 87) (.n 26 (.s 12 26) (.s 13 13)
  (.g 26 34 3)))) (.s 43 43) (.g 14 45 3)) (.g 8 8 3)) (.s 23 55) (.g 14 14 3)) (.g 3 23 3)) (.g
  13 13 3))) (.s 6 6) (.g 3 12 3))) (.s 6 9) (.g 3 15 3)) (.g 6 6 3))) (.g 3 14 8)) (.g 3 3 8))
  (.s 44 44) (.g 8 8 8)) (.s 5 44) (.g 8 14 3)) (.g 3 14 3)

def tree11_94_44 : Tree :=
  .n 56 (.n 55 (.s 1 55) (.n 57 (.s 1 56) (.s 2 55) (.n 3 (.s 1 3) (.n 6 (.n 58 (.n 7 (.s 1 6) (.n
  10 (.s 4 6) (.s 3 7) (.n 29 (.s 29 29) (.n 60 (.s 4 56) (.n 31 (.n 63 (.n 87 (.s 31 56) (.n 90
  (.n 62 (.s 1 62) (.s 2 60) (.n 9 (.n 12 (.s 6 6) (.n 65 (.s 9 56) (.n 27 (.s 4 27) (.s 2 27) (.n
  77 (.n 30 (.s 1 30) (.s 30 30) (.n 89 (.s 1 89) (.s 2 87) (.n 14 (.s 14 63) (.s 2 12) (.g 14 30
  5)))) (.s 12 65) (.g 5 27 5))) (.g 10 10 5)) (.g 5 12 5)) (.s 2 7) (.g 8 9 5))) (.s 3 87) (.g 8
  10 8)) (.g 5 10 8)) (.s 3 60) (.g 8 10 5)) (.s 2 29) (.g 8 31 5)) (.g 5 10 5)) (.g 10 29 5)))
  (.g 5 7 5)) (.s 3 55) (.g 5 8 5)) (.s 3 3) (.g 6 6 5)) (.n 53 (.n 52 (.s 1 52) (.n 54 (.s 1 53)
  (.s 2 52) (.g 3 54 3)) (.g 5 52 3)) (.s 2 53) (.g 3 5 5)))) (.g 5 5 5)) (.n 58 (.n 54 (.s 4 54)
  (.s 2 54) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 59 (.s 1 58) (.s 3 56) (.n 9 (.n 10 (.s 1 9)
  (.s 3 7) (.n 63 (.n 29 (.s 29 29) (.n 31 (.n 85 (.n 22 (.s 9 22) (.s 7 22) (.n 72 (.s 9 63) (.n
  89 (.s 4 85) (.n 75 (.n 17 (.s 17 58) (.s 17 72) (.g 17 22 5)) (.s 3 72) (.g 8 22 5)) (.g 22 22
  5)) (.g 5 22 5))) (.s 29 56) (.g 5 8 8)) (.s 2 29) (.g 8 31 5)) (.g 10 29 5)) (.s 7 56) (.g 8 10
  5))) (.s 2 7) (.g 5 9 5))) (.g 5 7 8)) (.s 3 3) (.g 6 6 8)) (.g 3 54 3))) (.s 2 56) (.g 5 8 5))
  (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 10 (.s 4 6) (.s 3 7) (.n 55 (.n 61 (.s 6 55) (.n 58 (.n
  63 (.n 29 (.s 29 29) (.n 31 (.n 59 (.s 1 58) (.s 2 59) (.n 9 (.n 64 (.s 1 63) (.s 3 61) (.n 14
  (.n 27 (.s 4 27) (.s 2 27) (.n 12 (.s 6 6) (.n 22 (.s 9 22) (.s 7 22) (.n 17 (.s 14 17) (.s 12
  17) (.g 17 22 5))) (.g 12 27 5))) (.s 7 7) (.g 5 14 5))) (.s 2 7) (.g 5 9 5))) (.s 2 29) (.g 8
  31 5)) (.g 10 29 5)) (.s 2 61) (.g 8 10 5)) (.s 3 58) (.g 5 8 5)) (.g 8 8 5)) (.n 58 (.n 29 (.s
  29 29) (.n 31 (.n 62 (.s 4 58) (.s 7 55) (.n 9 (.n 12 (.s 6 6) (.n 22 (.s 9 22) (.s 7 22) (.n 17
  (.n 89 (.s 31 58) (.n 34 (.s 17 17) (.s 34 55) (.g 5 34 5)) (.g 22 22 5)) (.s 12 17) (.g 17 22
  5))) (.g 5 12 5)) (.s 2 7) (.g 8 9 5))) (.s 2 29) (.g 8 31 5)) (.g 10 29 5)) (.s 3 55) (.g 5 8
  5)) (.g 5 5 5))) (.g 5 7 8)) (.s 3 3) (.g 5 6 5)) (.g 3 8 5))

def tree11_94_45 : Tree :=
  .n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 38 (.n 45 (.n 83 (.s 38 45) (.n 88 (.n 43 (.s 43 45)
  (.n 7 (.s 7 38) (.s 2 5) (.n 41 (.s 4 41) (.s 2 41) (.g 7 7 3))) (.g 8 8 3)) (.s 5 83) (.g 8 8
  8)) (.g 3 8 8)) (.n 43 (.n 47 (.s 4 43) (.s 2 45) (.n 10 (.n 33 (.s 10 33) (.n 78 (.n 77 (.s 1
  77) (.n 82 (.s 4 78) (.s 5 77) (.g 8 47 3)) (.g 3 47 3)) (.s 33 45) (.g 3 3 8)) (.g 3 3 3)) (.s
  5 5) (.g 10 10 3))) (.s 2 43) (.g 8 8 3)) (.n 10 (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 7
  (.n 14 (.s 4 10) (.s 5 9) tree11_94_43) (.s 2 5) (.g 7 11 3))) (.g 9 9 3)) (.s 5 5) (.g 8 10
  3))) (.n 33 (.n 43 (.n 10 (.s 10 33) (.s 5 5) (.n 40 (.n 47 (.s 4 43) (.n 83 (.s 40 43) (.n 45
  (.n 78 (.s 33 45) (.s 5 78) (.g 3 3 8)) (.s 2 45) (.g 8 10 3)) (.g 3 8 8)) (.g 10 10 3)) (.s 2
  38) (.g 3 10 3))) (.s 5 38) (.g 8 8 3)) (.s 5 33) (.g 3 3 3)) (.g 3 8 3))) (.n 84 (.n 85 (.s 1
  84) (.n 88 (.s 4 84) (.n 83 (.s 1 83) (.s 2 83) (.n 3 (.s 1 3) (.s 3 85) (.g 3 8 8))) (.g 8 8
  8)) (.g 5 8 8)) (.n 82 (.n 86 (.s 4 82) (.s 2 84) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 88 (.s
  6 82) (.n 9 (.n 81 (.s 1 81) (.s 3 81) (.n 18 (.s 9 9) (.n 10 (.s 1 9) (.s 3 7) (.n 90 (.n 91
  (.s 1 90) (.s 3 88) (.n 14 (.n 41 (.s 41 41) (.n 23 (.s 9 14) (.s 18 23) (.g 23 23 5)) (.g 5 41
  5)) (.s 7 7) (.g 5 14 8))) (.s 2 88) (.g 8 10 8))) (.g 18 18 5))) (.s 2 7) (.g 5 9 8)) (.g 8 8
  8)) (.g 7 7 8)) (.s 3 3) (.g 6 8 8)) (.n 78 (.s 4 78) (.n 83 (.s 1 82) (.n 6 (.n 80 (.n 7 (.s 1
  6) (.n 40 (.s 40 40) (.n 9 (.n 38 (.n 37 (.s 1 37) (.n 35 (.n 36 (.s 1 35) (.n 81 (.s 1 80) (.s
  2 81) (.n 18 (.s 9 9) (.s 18 18) (.g 18 18 5))) (.g 5 36 5)) (.s 2 35) (.g 3 5 3)) (.g 5 5 3))
  (.s 2 38) (.g 3 8 3)) (.s 2 7) (.g 5 9 8)) (.g 5 8 3)) (.g 7 7 8)) (.s 2 78) (.g 3 5 8)) (.s 6
  78) (.g 6 8 8)) (.g 3 8 8)) (.g 3 3 8)))) (.s 2 82) (.g 5 5 8)) tree11_94_44)

def tree11_94_46 : Tree :=
  .n 12 (.n 7 (.n 11 (.s 4 7) (.n 9 (.s 9 9) (.s 2 9) (.n 19 (.s 7 12) (.n 22 (.s 4 18) (.s 11 11)
  (.n 5 (.s 5 7) (.n 14 (.s 4 14) (.s 5 14) (.n 24 (.s 12 12) (.s 5 19) (.g 1 14 1))) (.g 5 8 1)))
  (.g 1 9 1))) (.g 1 1 1)) (.n 9 (.s 9 9) (.s 2 7) (.n 14 (.s 4 14) (.s 7 7) (.n 24 (.s 12 12) (.n
  26 (.n 31 (.n 22 (.s 4 18) (.s 2 22) (.n 5 (.s 5 26) (.s 2 5) (.g 5 8 1))) (.s 7 24) (.g 8 14
  1)) (.s 2 24) (.g 8 9 1)) (.g 1 14 1)))) (.n 24 (.s 12 12) (.n 22 (.s 4 18) (.s 2 22) (.n 6 (.s
  6 6) (.n 30 (.s 12 18) (.s 6 24) (.n 14 (.s 4 14) (.n 20 (.n 38 (.s 18 20) (.s 14 24) (.g 7 22
  1)) (.s 6 14) (.g 1 20 1)) (.g 7 14 1))) (.g 6 7 1))) (.g 7 8 1))) (.n 14 (.s 4 14) (.s 2 12)
  (.n 24 (.n 6 (.s 6 18) (.s 6 6) (.n 7 (.n 25 (.s 7 18) (.n 31 (.s 7 24) (.n 37 (.n 56 (.n 61 (.s
  24 37) (.n 63 (.s 7 56) (.s 2 61) (.g 1 8 6)) (.g 1 6 6)) (.s 25 31) (.g 1 1 6)) (.s 12 25) (.g
  14 14 1)) (.g 8 14 1)) (.g 8 8 1)) (.n 9 (.s 9 9) (.s 2 7) (.n 19 (.n 23 (.s 4 19) (.n 21 (.n 25
  (.s 4 21) (.s 2 23) (.g 8 8 1)) (.s 2 21) (.g 6 6 1)) (.g 6 8 1)) (.s 7 12) (.g 1 9 1))) (.n 22
  (.s 4 18) (.n 11 (.n 29 (.s 11 18) (.n 17 (.n 31 (.n 62 (.s 31 31) (.n 74 (.n 91 (.s 17 74) (.s
  29 62) (.g 14 14 7)) (.s 12 62) (.g 6 14 6)) (.g 1 7 6)) (.s 2 29) (.g 8 14 1)) (.s 12 17) (.g 1
  7 1)) (.g 6 14 1)) (.s 11 11) (.g 1 1 1)) (.g 6 7 1)))) (.s 12 12) (.g 1 14 1))) (.n 22 (.s 4
  18) (.n 11 (.n 29 (.s 11 18) (.n 7 (.s 4 7) (.s 7 22) (.n 24 (.n 28 (.s 4 24) (.n 20 (.s 4 20)
  (.s 2 20) (.n 30 (.n 36 (.s 18 18) (.n 41 (.s 11 30) (.n 72 (.n 82 (.n 76 (.s 4 72) (.n 78 (.s 4
  78) (.s 2 76) (.g 7 8 7)) (.g 1 12 7)) (.s 41 41) (.g 7 12 7)) (.s 36 36) (.g 1 8 7)) (.g 12 20
  1)) (.g 7 20 1)) (.s 2 28) (.g 1 20 1))) (.g 7 12 1)) (.s 2 22) (.g 7 8 1))) (.g 8 12 1)) (.s 11
  11) (.g 1 1 1)) (.g 1 12 1))

def tree11_94_47 : Tree :=
  .n 13 (.n 9 (.s 4 9) (.s 9 9) (.n 26 (.s 13 13) (.n 7 (.n 11 (.s 4 7) (.n 20 (.s 7 13) (.s 2 18)
  (.n 37 (.n 3 (.s 3 4) (.n 24 (.s 13 24) (.s 2 24) (.n 6 (.s 6 7) (.s 3 3) (.g 6 9 1))) (.g 3 8
  1)) (.s 11 26) (.g 8 20 1))) (.g 1 1 1)) (.n 11 (.n 25 (.n 24 (.s 11 13) (.s 2 24) (.n 14 (.s 11
  14) (.s 7 7) (.g 1 14 1))) (.s 7 18) (.g 8 8 1)) (.s 7 11) (.g 1 1 1)) (.n 24 (.n 11 (.s 11 13)
  (.n 20 (.s 4 20) (.s 2 18) (.n 37 (.s 13 24) (.s 11 26) (.g 8 20 1))) (.g 1 1 1)) (.s 2 24) (.g
  7 8 1))) (.g 8 9 1))) (.n 11 (.n 15 (.s 4 11) (.s 2 13) (.n 5 (.n 9 (.s 4 5) (.s 9 9) (.n 26 (.n
  16 (.s 5 11) (.s 2 16) (.n 6 (.s 5 6) (.n 3 (.n 31 (.s 5 26) (.s 13 18) (.n 7 (.s 3 4) (.s 6 7)
  (.g 7 15 1))) (.s 3 3) (.g 3 3 1)) (.g 1 6 1))) (.s 13 13) (.g 8 9 1))) (.s 5 13) (.g 1 5 1)))
  (.s 2 11) (.g 1 1 1)) (.n 27 (.n 23 (.s 4 23) (.n 25 (.n 21 (.s 4 21) (.s 2 21) (.n 31 (.s 4 27)
  (.n 29 (.s 4 25) (.s 2 29) (.n 46 (.n 19 (.s 19 27) (.n 12 (.n 38 (.n 6 (.s 6 6) (.n 11 (.s 11
  27) (.n 3 (.n 7 (.s 3 4) (.s 7 11) (.g 7 13 1)) (.s 3 3) (.g 1 3 1)) (.g 1 1 1)) (.g 6 6 1)) (.s
  19 19) (.g 8 21 1)) (.s 12 19) (.g 8 12 1)) (.g 1 19 1)) (.s 23 23) (.g 8 29 1))) (.g 1 21 1)))
  (.s 2 23) (.g 8 8 1)) (.g 1 13 1)) (.n 25 (.n 29 (.s 4 25) (.s 2 27) (.n 3 (.n 7 (.s 3 4) (.n 11
  (.n 14 (.s 3 11) (.s 7 7) (.n 36 (.s 11 25) (.s 18 18) (.g 13 14 1))) (.s 7 11) (.g 1 1 1)) (.g
  7 13 1)) (.n 21 (.s 4 21) (.s 3 18) (.n 6 (.n 10 (.s 4 6) (.n 12 (.s 6 6) (.s 2 10) (.g 8 12 1))
  (.g 10 10 1)) (.s 3 3) (.g 6 6 1))) (.g 1 3 1))) (.s 2 25) (.g 8 8 1)) (.n 9 (.n 5 (.s 4 5) (.n
  3 (.n 23 (.n 7 (.s 3 4) (.s 2 5) (.n 20 (.s 3 20) (.s 2 18) (.n 36 (.n 72 (.s 36 36) (.n 74 (.n
  77 (.s 3 74) (.s 5 72) (.g 1 13 7)) (.s 2 72) (.g 1 1 8)) (.g 1 8 7)) (.s 18 18) (.g 7 20 1))))
  (.s 5 18) (.g 1 13 1)) (.s 2 3) (.g 1 3 1)) (.g 5 13 1)) (.s 9 9) (.g 9 9 1)))

def tree11_94_48 : Tree :=
  .n 5 (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 81 (.s 5 81) (.n 3 (.n 47 (.s 3 44) (.n 49 (.s 5 44) (.s
  2 47) (.n 89 (.s 3 86) (.n 91 (.s 5 86) (.s 2 89) (.n 8 (.s 3 5) (.s 2 6) (.n 88 (.s 44 44) (.n
  7 (.n 82 (.n 14 (.s 7 7) (.n 51 (.s 7 44) (.n 83 (.s 1 82) (.s 2 81) (.n 39 (.s 5 39) (.n 12 (.s
  5 7) (.s 2 10) (.n 37 (.s 7 37) (.s 2 37) (.n 77 (.s 5 77) (.n 11 (.n 18 (.s 7 11) (.n 9 (.n 35
  (.s 9 35) (.n 38 (.s 38 44) (.s 38 39) (.n 17 (.n 78 (.n 75 (.s 3 75) (.s 2 75) (.n 27 (.s 17
  27) (.n 13 (.n 31 (.s 13 31) (.n 33 (.s 11 33) (.s 2 31) (.n 22 (.s 5 17) (.n 73 (.s 5 73) (.s
  22 51) (.g 4 33 4)) (.g 22 33 4))) (.g 8 31 4)) (.s 13 14) (.g 13 38 4)) (.g 12 27 4))) (.s 10
  78) (.g 4 38 4)) (.s 17 18) (.g 17 38 4))) (.g 12 35 4)) (.s 9 9) (.g 4 9 4)) (.g 18 37 4)) (.s
  11 77) (.g 4 11 8)) (.g 4 37 4)))) (.g 8 39 4))) (.g 4 51 4)) (.g 14 41 4)) (.s 6 82) (.g 4 42
  4)) (.s 7 81) (.g 7 8 8)) (.g 8 8 8)))) (.g 4 49 4))) (.g 4 47 4)) (.s 3 3) (.g 3 3 4)) (.g 4 41
  4)) (.g 10 41 4)) (.g 6 45 4)) (.n 3 (.n 10 (.n 6 (.s 3 3) (.n 9 (.s 1 9) (.n 83 (.s 3 83) (.s 2
  83) (.n 7 (.s 3 7) (.s 2 5) (.n 8 (.n 12 (.n 20 (.s 8 12) (.n 16 (.s 8 8) (.n 11 (.s 1 10) (.s 2
  9) (.n 36 (.s 8 36) (.s 16 20) (.g 11 36 4))) (.g 4 16 7)) (.g 4 20 7)) (.s 6 6) (.g 12 12 7))
  (.s 2 6) (.g 4 7 8)))) (.g 9 42 4)) (.g 6 45 4)) (.s 5 5) (.g 10 41 4)) (.s 2 3) (.g 3 3 4)) (.g
  4 5 4)

def tree11_94_49 : Tree :=
  .n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 7) (.n 16 (.s 8 8) (.n 25 (.n 19 (.s 19 25) (.n 50 (.s
  25 25) (.n 3 (.n 5 (.s 3 5) (.n 47 (.s 3 44) (.n 52 (.s 8 44) (.s 2 50) (.n 17 (.s 8 17) (.s 2
  17) (.n 94 (.n 6 (.s 3 3) (.n 12 (.n 24 (.s 1 24) (.s 5 19) (.n 91 (.s 3 91) (.n 85 (.n 77 (.s 8
  77) (.n 71 (.n 70 (.s 1 70) (.n 64 (.n 67 (.s 3 64) (.n 69 (.s 25 44) (.s 2 67) (.n 11 (.s 1 11)
  (.s 2 9) (.n 22 (.s 3 22) (.s 6 16) (.g 11 22 4)))) (.g 7 24 4)) (.s 6 64) (.g 4 24 4)) (.g 17
  17 4)) (.s 6 71) (.g 4 4 7)) (.g 17 24 4)) (.s 6 85) (.g 4 45 4)) (.g 4 24 7))) (.s 6 6) (.g 4
  12 4)) (.g 6 17 7)) (.s 47 47) (.g 17 41 4)))) (.g 4 7 4)) (.g 4 5 4)) (.s 3 16) (.g 7 7 3)) (.g
  7 7 4)) (.g 4 19 7)) (.s 9 16) (.g 25 25 4)) (.g 7 16 7))) (.g 9 41 4)) (.n 3 (.n 6 (.s 3 3) (.s
  2 6) (.n 16 (.n 28 (.s 16 28) (.n 26 (.n 25 (.s 1 25) (.n 15 (.s 1 15) (.s 15 28) (.n 17 (.s 1
  16) (.s 8 17) (.g 15 17 6))) (.g 25 25 4)) (.s 2 26) (.g 6 26 6)) (.g 4 28 6)) (.s 8 8) (.g 16
  16 6))) (.n 5 (.n 6 (.s 1 5) (.s 2 6) (.n 16 (.n 28 (.s 16 28) (.n 25 (.n 26 (.s 1 25) (.s 2 26)
  (.g 6 26 6)) (.s 3 25) (.g 25 25 4)) (.g 4 28 6)) (.s 8 8) (.g 16 16 6))) (.s 2 3) (.g 4 5 4))
  (.n 6 (.n 5 (.s 1 5) (.n 7 (.s 1 6) (.s 2 5) (.g 7 7 3)) (.g 4 5 4)) (.s 2 6) (.g 3 6 4))) (.n
  88 (.s 44 44) (.n 50 (.n 6 (.s 6 44) (.n 25 (.s 25 25) (.n 49 (.s 1 49) (.s 6 43) (.n 94 (.s 44
  50) (.s 6 88) (.n 18 (.n 9 (.s 9 9) (.n 7 (.n 11 (.s 7 11) (.s 2 9) (.g 11 11 8)) (.s 2 7) (.g 7
  7 8)) (.g 4 9 4)) (.s 18 25) (.g 4 18 8)))) (.g 25 25 4)) (.g 6 8 8)) (.n 7 (.n 25 (.n 48 (.n 52
  (.n 6 (.s 1 6) (.n 37 (.s 7 37) (.s 6 37) (.n 77 (.s 25 52) (.n 27 (.s 25 27) (.s 27 50) (.n 71
  (.n 23 (.s 23 25) (.n 46 (.s 25 46) (.s 23 23) (.g 4 46 4)) (.g 23 27 4)) (.s 6 71) (.g 8 27
  4))) (.g 4 37 4))) (.g 6 8 8)) (.s 2 50) (.g 8 8 4)) (.s 2 48) (.g 4 8 4)) (.s 25 25) (.g 25 25
  4)) (.s 7 43) (.g 7 7 8)) (.n 90 (.n 46 (.s 44 46) (.n 89 (.s 1 89) (.s 43 46) (.g 8 45 4)) (.g
  4 46 4)) (.s 2 88) (.g 4 50 4))) (.g 8 8 8))

def tree11_94_50 : Tree :=
  .n 19 (.s 1 19) (.n 3 (.n 83 (.n 84 (.s 1 83) (.n 21 (.s 1 20) (.s 2 19) (.n 45 (.s 1 44) (.s 19
  45) (.n 86 (.s 3 83) (.s 2 84) (.n 82 (.s 1 82) (.s 2 82) (.n 6 (.s 3 3) (.n 23 (.s 3 20) (.n 25
  (.n 61 (.n 5 (.s 5 20) (.n 7 (.n 62 (.s 1 61) (.s 2 62) (.n 13 (.s 7 13) (.s 6 13) (.g 13 13
  4))) (.s 2 5) (.g 7 43 4)) (.g 4 5 4)) (.s 23 61) (.g 4 21 4)) (.s 2 23) (.g 21 25 4)) (.g 23 23
  4)) (.g 4 24 6)))))) (.g 24 24 4)) (.s 19 64) (.g 4 43 4)) (.s 3 19) (.g 3 4 4)) (.n 10 (.s 10
  10) (.n 74 (.n 54 (.s 20 54) (.s 10 54) (.n 94 (.s 20 74) (.n 84 (.n 83 (.s 1 83) (.n 30 (.s 30
  44) (.s 30 64) (.n 85 (.s 1 84) (.s 2 83) (.g 19 30 4))) (.g 4 43 4)) (.s 10 84) (.g 24 24 4))
  (.g 4 54 4))) (.s 10 64) (.g 19 19 4)) (.n 6 (.n 3 (.s 3 3) (.n 50 (.s 6 44) (.n 5 (.s 1 5) (.s
  2 3) (.n 53 (.n 45 (.s 1 44) (.n 88 (.s 44 44) (.n 54 (.s 1 53) (.n 73 (.s 20 53) (.n 51 (.n 70
  (.n 47 (.s 6 47) (.s 2 45) (.n 7 (.s 1 6) (.n 52 (.s 1 51) (.s 2 50) (.n 11 (.n 9 (.s 9 11) (.s
  2 7) (.n 90 (.s 20 70) (.s 2 88) (.g 4 5 9))) (.s 11 11) (.g 5 11 4))) (.g 4 7 4))) (.s 3 70)
  (.g 10 24 4)) (.s 3 51) (.g 5 10 4)) (.g 4 24 5)) (.g 4 5 5)) (.g 19 24 5)) (.g 4 5 4)) (.s 3
  50) (.g 4 4 5))) (.g 4 10 4)) (.g 3 4 4)) (.n 70 (.n 50 (.s 20 50) (.n 56 (.n 12 (.s 12 44) (.s
  6 6) (.n 52 (.n 72 (.s 20 52) (.s 22 50) (.g 12 24 4)) (.s 2 50) (.g 4 12 4))) (.s 6 50) (.g 10
  10 4)) (.g 4 10 4)) (.s 6 64) (.g 10 24 4)) (.n 62 (.n 61 (.s 1 61) (.n 3 (.n 59 (.s 3 59) (.s 2
  59) (.g 4 19 4)) (.s 3 61) (.g 6 10 3)) (.g 6 19 4)) (.s 2 62) (.g 4 4 6))))

def tree11_94_51 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 45 (.s 1 44) (.n 25 (.s 1 24) (.s 3 22) (.n 90
  (.n 46 (.s 44 46) (.n 84 (.s 6 84) (.n 92 (.n 86 (.s 6 86) (.s 2 84) (.g 25 25 4)) (.s 46 46)
  (.g 4 43 5)) (.g 5 43 4)) (.g 5 5 4)) (.s 45 45) (.g 20 25 5))) (.g 4 5 4))) (.g 3 4 4)) (.n 3
  (.n 12 (.s 12 12) (.s 6 6) (.n 68 (.s 24 44) (.n 26 (.n 52 (.s 26 26) (.n 70 (.s 26 44) (.s 2
  68) (.n 30 (.n 14 (.s 14 30) (.n 50 (.s 24 26) (.s 2 50) (.n 7 (.n 10 (.s 3 7) (.n 17 (.s 7 17)
  (.n 5 (.n 74 (.s 30 44) (.s 6 68) (.n 19 (.s 5 19) (.s 2 17) (.g 19 19 4))) (.s 5 5) (.g 5 20
  5)) (.g 17 17 4)) (.g 4 10 4)) (.s 7 7) (.g 7 7 4))) (.g 14 20 4)) (.s 22 30) (.g 4 30 4))) (.g
  4 12 4)) (.n 52 (.n 48 (.s 24 24) (.s 22 26) (.n 8 (.s 8 44) (.s 2 6) (.g 4 8 4))) (.s 26 26)
  (.g 4 12 4)) (.n 66 (.n 74 (.n 88 (.s 44 44) (.n 90 (.s 24 66) (.s 2 88) (.n 28 (.n 50 (.s 24
  50) (.n 52 (.s 24 28) (.s 2 50) (.g 4 12 4)) (.g 4 50 4)) (.s 6 22) (.g 26 28 4))) (.g 26 26 4))
  (.s 6 68) (.g 12 26 4)) (.s 2 66) (.g 4 26 4))) (.g 12 20 4))) (.s 3 3) (.g 3 4 4)) (.n 48 (.s
  24 24) (.n 46 (.n 70 (.s 24 46) (.s 22 48) (.n 12 (.s 12 12) (.n 10 (.n 14 (.s 10 14) (.s 2 12)
  (.g 14 20 4)) (.s 2 10) (.g 6 10 6)) (.g 4 12 6))) (.s 2 46) (.g 4 6 4)) (.g 6 6 4))

def tree11_94_52 : Tree :=
  .n 46 (.n 90 (.s 44 46) (.s 2 88) (.n 11 (.n 10 (.s 1 10) (.n 14 (.s 3 11) (.n 12 (.s 1 11) (.s
  2 10) (.n 92 (.s 46 46) (.n 9 (.n 16 (.s 5 11) (.s 2 14) (.n 15 (.n 30 (.s 15 15) (.n 52 (.n 60
  (.n 61 (.s 1 60) (.s 22 61) (.n 53 (.s 1 52) (.s 30 53) (.n 93 (.n 84 (.s 9 84) (.n 42 (.n 21
  (.s 21 21) (.n 27 (.s 15 27) (.s 6 21) (.g 27 27 4)) (.g 4 21 4)) (.s 42 42) (.g 12 42 4)) (.g
  24 24 4)) (.s 10 83) (.g 4 53 4)))) (.s 30 30) (.g 4 20 4)) (.s 22 30) (.g 4 12 4)) (.g 24 30
  4)) (.n 30 (.n 68 (.n 60 (.s 30 30) (.n 38 (.s 30 38) (.s 22 38) (.g 16 38 4)) (.g 4 20 4)) (.s
  15 68) (.g 8 24 4)) (.s 15 15) (.g 24 30 4)) (.n 94 (.n 48 (.s 46 48) (.n 50 (.s 44 50) (.s 2
  48) (.g 4 50 4)) (.g 4 8 4)) (.s 2 92) (.g 15 43 4)))) (.s 9 83) (.g 9 9 8)) (.g 8 12 8))) (.g 4
  14 8)) (.g 8 10 8)) (.s 11 11) (.g 11 43 4))) (.n 48 (.n 52 (.n 68 (.n 92 (.s 44 48) (.s 46 46)
  (.n 16 (.s 16 52) (.s 6 16) (.g 4 16 8))) (.s 22 46) (.g 8 24 4)) (.s 6 46) (.g 8 8 4)) (.s 2
  46) (.g 4 8 4)) (.n 86 (.n 90 (.n 87 (.s 1 86) (.n 81 (.s 5 81) (.s 2 81) (.n 85 (.s 1 85) (.s 2
  83) (.n 89 (.s 1 89) (.s 2 87) (.n 93 (.s 3 90) (.s 6 87) (.n 11 (.n 14 (.s 3 11) (.n 33 (.s 11
  33) (.n 7 (.n 37 (.s 7 37) (.n 39 (.s 5 39) (.s 2 37) (.n 18 (.s 7 11) (.n 79 (.s 7 79) (.n 9
  (.n 53 (.s 9 44) (.n 42 (.s 42 44) (.s 37 42) (.n 82 (.n 35 (.s 9 35) (.s 2 33) (.n 75 (.s 7 75)
  (.s 22 53) (.g 4 35 4))) (.s 6 82) (.g 4 42 4))) (.g 4 53 4)) (.s 9 9) (.g 4 9 8)) (.g 4 39 4))
  (.g 18 39 4))) (.g 8 37 4)) (.s 7 7) (.g 7 46 4)) (.g 20 33 4)) (.g 14 43 4)) (.s 11 11) (.g 11
  46 4)))))) (.g 8 43 4)) (.s 2 88) (.g 8 46 4)) (.s 2 86) (.g 4 46 4))

def tree11_94_53 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 80 (.n 5 (.s 1 5) (.s 2 3) (.n 61 (.n 74 (.s 6 74) (.n 55 (.s 6 55) (.n
  76 (.n 53 (.n 70 (.s 6 70) (.n 54 (.s 1 53) (.n 92 (.n 46 (.s 46 46) (.n 81 (.s 1 80) (.s 2 81)
  (.n 8 (.s 8 53) (.s 8 46) (.g 4 5 8))) (.g 5 5 4)) (.s 22 70) (.g 4 43 5)) (.g 4 5 5)) (.g 5 20
  5)) (.s 2 53) (.g 4 4 5)) (.s 2 74) (.g 20 20 4)) (.g 5 5 5)) (.g 5 24 5)) (.s 22 61) (.g 5 20
  4))) (.s 3 80) (.g 20 24 4)) (.g 3 4 4)) (.n 3 (.n 5 (.n 8 (.s 3 5) (.s 2 6) (.n 88 (.s 44 44)
  tree11_94_52 (.g 8 8 8))) (.n 88 (.s 44 44) (.s 5 83) (.n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2
  5) (.n 74 (.n 77 (.s 3 74) (.s 6 77) (.g 7 7 7)) (.s 9 74) (.g 4 7 7))) (.g 9 43 4)) (.s 2 6)
  (.g 8 8 8))) (.n 61 (.n 60 (.s 1 60) (.n 54 (.n 53 (.s 1 53) (.n 55 (.s 1 54) (.s 2 53) (.g 5 5
  5)) (.g 4 4 5)) (.s 6 54) (.g 4 5 5)) (.g 4 20 4)) (.s 22 61) (.g 5 20 4))) (.s 3 3) (.g 3 4 4))
  (.n 85 (.n 84 (.s 1 84) (.n 82 (.n 3 (.s 3 82) (.n 86 (.s 1 85) (.s 2 84) (.n 25 (.n 26 (.s 1
  25) (.n 60 (.s 25 60) (.n 28 (.n 48 (.n 16 (.s 16 28) (.n 76 (.s 28 48) (.s 16 60) (.g 20 20 4))
  (.g 16 16 6)) (.s 22 26) (.g 6 6 4)) (.s 2 26) (.g 4 28 6)) (.g 4 20 4)) (.g 24 26 4)) (.s 3 22)
  (.g 25 25 4))) (.g 3 4 4)) (.s 2 82) (.g 4 24 6)) (.g 24 24 4)) (.s 2 83) (.g 6 43 4))

def tree11_94_54 : Tree :=
  .n 82 (.n 83 (.s 1 82) (.n 81 (.s 1 81) (.s 2 81) (.n 41 (.s 41 41) (.n 39 (.s 5 39) (.s 2 39)
  (.n 6 (.s 1 5) (.n 3 (.n 79 (.s 3 79) (.n 8 (.s 3 5) (.s 2 6) (.n 47 (.s 3 44) (.s 6 41) (.n 85
  (.s 3 82) (.s 2 83) (.n 9 (.n 10 (.s 1 9) (.n 91 (.s 9 82) (.n 38 (.s 38 44) (.s 38 41) (.n 12
  (.s 3 9) (.s 2 10) (.n 86 (.n 35 (.s 9 35) (.s 6 35) (.n 93 (.n 14 (.s 5 9) (.n 7 (.s 7 86) (.s
  7 7) (.g 4 7 4)) (.g 14 35 4)) (.s 2 91) (.g 22 35 4))) (.s 2 86) (.g 12 38 4)))) (.g 8 47 4))
  (.g 10 39 4)) (.s 9 79) (.g 4 9 8))))) (.g 4 39 4)) (.s 3 3) (.g 3 4 4)) (.g 6 39 4))) (.g 4 41
  4))) (.g 4 43 4)) (.n 80 (.n 6 (.s 1 5) (.s 6 82) (.n 85 (.s 5 80) (.n 3 (.n 83 (.s 3 80) (.s 2
  83) (.g 4 43 4)) (.s 3 82) (.g 3 4 4)) (.g 6 43 4))) (.s 2 80) (.g 22 22 4)) (.n 6 (.s 1 5) (.n
  3 (.n 8 (.s 3 5) (.s 2 6) (.n 25 (.n 24 (.s 1 24) (.n 48 (.n 26 (.s 1 25) (.s 2 24) (.n 20 (.s 5
  20) (.n 10 (.s 5 5) (.s 10 10) (.n 86 (.n 50 (.s 25 25) (.n 38 (.s 38 48) (.s 38 50) (.g 8 38
  4)) (.g 4 10 4)) (.s 2 86) (.g 4 10 8))) (.g 20 26 4))) (.s 24 24) (.g 4 8 4)) (.g 22 24 4)) (.n
  23 (.n 24 (.s 1 23) (.n 48 (.n 18 (.s 5 18) (.s 6 18) (.n 94 (.n 28 (.s 5 23) (.n 52 (.n 42 (.s
  42 52) (.n 84 (.n 87 (.s 3 84) (.n 49 (.s 1 48) (.s 24 25) (.n 89 (.s 5 84) (.s 2 87) (.g 4 49
  4))) (.g 8 43 4)) (.s 42 42) (.g 4 8 8)) (.g 4 42 4)) (.s 24 28) (.g 8 8 4)) (.g 18 28 4)) (.s 6
  88) (.g 4 18 8))) (.s 24 24) (.g 4 8 4)) (.g 22 24 4)) (.s 2 23) (.g 23 23 4)) (.n 86 (.n 42 (.s
  42 44) (.n 21 (.n 23 (.s 21 23) (.n 65 (.s 21 44) (.s 23 42) (.g 4 25 4)) (.g 23 23 4)) (.s 21
  21) (.g 21 25 4)) (.g 4 42 4)) (.s 2 86) (.g 25 25 4)))) (.s 3 3) (.g 3 4 4)) (.g 6 22 6))

def tree11_94_55 : Tree :=
  .n 88 (.s 44 44) (.n 5 tree11_94_54 (.n 3 (.n 83 (.n 80 (.s 3 80) (.n 86 (.s 3 83) (.s 2 86) (.n
  7 (.n 82 (.s 1 82) (.s 2 80) (.n 6 (.s 1 6) (.n 8 (.s 1 7) (.s 2 6) (.n 10 (.s 3 7) (.s 5 5) (.g
  4 10 8))) (.g 6 22 6))) (.s 2 5) (.g 7 43 4))) (.g 22 22 4)) (.s 5 83) (.g 4 43 4)) (.s 2 3) (.g
  3 4 4)) (.n 45 (.s 1 44) (.n 9 (.n 53 (.s 9 44) (.n 55 (.n 46 (.s 9 46) (.n 92 (.n 8 (.s 1 8)
  (.s 8 45) (.n 48 (.s 44 48) (.s 2 46) (.g 4 8 4))) (.s 46 46) (.g 4 43 5)) (.g 5 5 4)) (.s 2 53)
  (.g 5 5 5)) (.g 4 4 5)) (.n 54 (.n 53 (.s 1 53) (.n 55 (.s 1 54) (.s 2 53) (.g 5 5 5)) (.g 4 4
  5)) (.s 9 45) (.g 4 5 5)) (.n 90 (.n 46 (.s 44 46) (.n 91 (.s 1 90) (.s 45 46) (.g 5 5 9)) (.g 5
  5 4)) (.s 2 88) (.g 4 5 9))) (.g 4 5 4))) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 45
  (.s 1 44) (.n 47 (.n 48 (.s 1 47) (.s 3 45) (.g 4 48 4)) (.s 2 45) (.g 5 47 4)) (.g 4 5 4))) (.g
  3 4 4)) (.n 3 (.n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 7) (.n 45 (.s 1 44) (.n 47 (.s 3 44) (.s
  2 45) (.g 4 7 4)) (.g 7 45 4))) (.g 9 43 4)) (.s 2 6) (.g 8 8 8)) (.s 3 3) (.g 3 4 4)) (.n 82
  (.n 83 (.s 1 82) (.n 85 (.n 3 (.s 3 82) (.n 80 (.n 81 (.s 1 80) (.s 2 81) (.n 5 (.s 5 80) (.s 2
  3) (.g 5 22 6))) (.s 3 80) (.g 22 22 4)) (.g 3 4 4)) (.s 2 83) (.g 6 43 4)) (.g 4 43 4)) (.n 80
  (.n 3 (.n 83 (.s 3 80) (.n 41 (.s 3 41) (.s 41 41) (.n 81 (.s 1 80) (.s 2 81) (.g 4 41 4))) (.g
  4 43 4)) (.n 85 (.n 5 (.s 5 80) (.s 2 3) (.n 84 (.s 1 84) (.s 2 82) (.g 5 43 4))) (.s 3 82) (.g
  6 43 4)) (.g 3 4 4)) (.s 2 80) (.g 22 22 4)) (.g 6 22 6)))

def tree11_94_56 : Tree :=
  .n 43 (.s 1 43) (.n 45 (.s 1 44) (.s 2 43) (.n 41 (.n 85 (.s 41 44) (.n 42 (.s 1 41) (.s 42 43)
  (.n 3 (.s 3 41) (.n 82 (.s 41 41) (.s 3 82) (.g 4 42 4)) (.g 3 3 4))) (.g 4 45 4)) (.s 2 41) (.n
  86 (.n 85 (.s 1 85) (.n 42 (.s 42 44) (.s 42 43) (.n 87 (.s 1 86) (.s 2 85) tree11_94_48)) (.g 4
  45 4)) (.s 43 43) tree11_94_49))) (.n 22 (.s 22 22) (.n 20 (.n 24 (.s 20 24) (.s 2 22) (.n 64
  (.s 20 44) tree11_94_50 (.g 4 24 4))) (.s 2 20) (.n 24 tree11_94_51 (.s 2 22) (.n 83 (.n 84 (.s
  1 83) (.n 82 (.s 1 82) (.s 2 82) (.n 42 (.n 86 (.s 42 44) (.s 2 84) (.n 5 (.n 6 (.s 1 5) (.n 3
  (.n 80 (.s 3 80) (.n 78 (.s 5 78) (.s 2 78) (.n 21 (.s 21 21) (.n 23 (.n 46 (.s 23 23) (.n 60
  (.s 23 60) (.n 25 (.n 30 (.s 5 25) (.s 30 30) (.g 20 30 4)) (.s 21 25) (.g 25 25 4)) (.g 4 20
  4)) (.g 4 46 4)) (.s 2 21) (.g 23 23 4)) (.g 21 21 4))) (.g 20 24 4)) (.s 3 3) (.g 3 4 4)) (.g 4
  24 6)) (.n 3 (.n 7 (.n 6 (.s 1 6) (.n 10 (.s 3 7) (.s 5 5) (.n 8 (.s 1 7) (.s 2 6) (.g 4 10 8)))
  (.g 4 24 6)) (.s 2 5) (.g 7 43 4)) (.s 2 3) (.g 3 4 4)) (.n 21 (.s 21 21) (.n 23 (.n 46 (.s 23
  23) (.n 60 (.s 23 60) (.n 30 (.n 7 (.s 7 23) (.n 53 (.s 23 30) (.s 7 46) (.g 4 4 5)) (.g 7 43
  4)) (.s 30 30) (.g 20 30 4)) (.g 4 20 4)) (.g 4 46 4)) (.s 2 21) (.g 23 23 4)) (.g 20 21 5))))
  (.s 42 42) (.g 4 42 4))) (.g 24 24 4)) tree11_94_53 (.g 4 43 4)))) tree11_94_55)

def tree11_94_57 : Tree :=
  .n 11 (.n 3 (.n 14 (.s 3 11) (.n 41 (.s 3 41) (.n 55 (.s 11 44) (.s 14 41) (.n 6 (.s 3 3) (.n 8
  (.s 3 8) (.s 2 6) (.n 88 (.s 44 44) (.n 74 (.n 77 (.s 3 74) (.n 47 (.s 3 44) (.s 6 41) (.n 91
  (.n 17 (.s 17 74) (.n 23 (.n 34 (.s 11 23) (.s 17 17) (.g 4 34 1)) (.s 6 17) (.g 23 23 1)) (.g 4
  4 1)) (.s 14 77) (.g 8 47 4))) (.g 1 4 8)) (.s 14 74) (.g 1 1 8)) (.g 8 8 8))) (.n 16 (.n 5 (.s
  5 11) (.n 19 (.s 3 16) (.s 5 14) (.g 4 6 1)) (.g 4 6 5)) (.s 2 14) (.g 1 6 1)))) (.g 1 4 4)) (.g
  1 4 1)) (.n 5 (.n 6 (.s 5 6) (.s 3 3) (.n 16 (.s 5 11) (.n 14 (.n 19 (.s 5 14) (.s 3 16) (.g 4 6
  1)) (.s 2 14) (.g 1 4 1)) (.g 1 6 1))) (.s 2 3) (.n 55 (.s 11 44) (.n 53 (.n 42 (.s 11 42) (.n
  45 (.n 6 (.n 17 (.s 6 11) (.n 38 (.s 6 38) (.s 17 38) (.g 1 1 4)) (.g 4 4 1)) (.s 3 3) (.n 21
  (.n 64 (.s 11 53) (.n 66 (.s 21 45) (.s 2 64) (.g 6 6 6)) (.g 4 6 6)) (.s 21 21) (.g 6 6 1)))
  (.s 3 42) (.g 4 5 4)) (.g 1 5 4)) (.s 2 53) (.g 4 4 5)) (.g 5 5 5))) (.n 33 (.s 11 33) (.n 31
  (.n 13 (.s 13 31) (.n 42 (.s 11 31) (.n 15 (.n 29 (.s 15 29) (.s 13 29) (.g 1 1 3)) (.s 2 13)
  (.g 3 3 1)) (.g 3 3 4)) (.g 1 3 1)) (.s 2 31) (.g 1 3 3)) (.g 3 3 3))) (.n 22 (.s 22 22) (.s 11
  11) (.n 9 (.n 35 (.s 9 35) (.n 53 (.s 9 44) (.n 18 (.s 9 9) (.s 18 35) (.n 88 (.s 44 44) (.s 35
  53) (.n 51 (.n 7 (.s 7 44) (.n 5 (.n 14 (.s 5 9) (.s 7 7) (.g 1 4 1)) (.s 2 5) (.g 4 5 1)) (.g 7
  18 7)) (.s 2 51) (.g 1 51 4)))) (.g 22 22 1)) (.g 4 22 1)) (.s 2 9) (.g 4 9 1))) (.g 1 1 1)

def tree11_94_58 : Tree :=
  .n 86 (.n 90 (.n 48 (.s 42 48) (.n 37 (.s 5 37) (.n 39 (.s 3 39) (.s 2 37) (.n 83 (.s 3 83) (.n
  47 (.s 5 42) (.s 37 47) (.n 7 (.n 91 (.s 1 90) (.n 79 (.s 7 79) (.n 81 (.s 5 81) (.s 2 79) (.n
  85 (.s 1 85) (.s 2 83) (.n 10 (.s 3 7) (.n 93 (.s 3 90) (.s 2 91) (.n 11 (.n 18 (.s 7 11) (.n 9
  (.n 12 (.s 1 11) (.s 2 10) (.n 33 (.s 9 33) (.n 35 (.s 7 35) (.s 2 33) (.n 22 (.s 11 11) (.s 22
  22) (.g 22 35 4))) (.g 12 33 4))) (.s 9 9) (.g 4 9 8)) (.g 18 39 4)) (.s 11 37) (.g 11 46 4)))
  (.g 10 39 4)))) (.g 4 39 4)) (.g 8 47 4)) (.s 7 37) (.g 4 7 4))) (.g 8 39 4))) (.n 81 (.s 5 81)
  (.n 83 (.s 3 83) (.s 2 81) (.n 10 (.s 5 5) (.n 39 (.s 3 39) (.n 87 (.s 1 86) (.s 6 81) (.n 91
  (.s 1 90) (.s 10 81) (.n 9 (.n 14 (.s 5 9) (.n 7 (.n 12 (.s 3 9) (.s 2 10) (.n 35 (.s 7 35) (.n
  33 (.s 9 33) (.s 2 33) (.n 22 (.n 11 (.s 11 11) (.n 15 (.s 7 15) (.n 73 (.n 80 (.s 7 73) (.n 21
  (.s 1 21) (.s 6 15) (.n 78 (.s 5 73) (.s 2 78) (.g 21 21 4))) (.g 4 4 8)) (.s 11 73) (.g 4 33
  4)) (.g 4 15 8)) (.g 4 11 8)) (.s 22 22) (.g 22 33 4))) (.g 12 35 4))) (.s 7 7) (.g 4 7 8)) (.g
  14 37 4)) (.s 9 39) (.g 9 46 4)))) (.g 8 39 4)) (.g 10 37 4))) (.g 8 37 4))) (.g 4 8 4)) (.s 6
  84) (.g 8 46 4)) (.s 2 84) (.g 4 46 4)

def tree11_94_59 : Tree :=
  .n 39 (.n 47 (.s 39 47) (.n 49 (.s 39 49) (.s 2 47) (.n 89 (.s 1 88) (.n 93 (.s 5 88) (.n 91 (.s
  3 88) (.s 2 89) (.n 6 (.s 1 5) (.n 38 (.s 1 38) (.s 6 38) (.n 78 (.s 39 39) (.n 11 (.n 15 (.n 84
  (.n 83 (.s 1 83) (.s 6 83) (.n 12 (.s 1 11) (.s 6 6) (.n 35 (.n 51 (.s 35 51) (.n 7 (.n 22 (.s 7
  15) (.s 22 22) (.n 50 (.s 11 39) (.s 6 44) (.n 10 (.s 1 10) (.n 33 (.n 48 (.s 15 33) (.n 66 (.s
  33 33) (.n 56 (.n 41 (.s 15 41) (.s 2 41) (.n 14 (.s 1 14) (.n 29 (.n 62 (.s 29 33) (.s 14 48)
  (.g 4 22 4)) (.s 14 29) (.g 22 29 4)) (.g 14 41 4))) (.s 10 56) (.g 8 12 4)) (.g 8 22 4)) (.g 4
  8 4)) (.s 10 33) (.g 22 33 4)) (.g 4 10 4)))) (.s 7 44) (.g 8 12 7)) (.g 4 51 4)) (.s 35 43) (.g
  12 35 4)))) (.s 6 78) (.g 4 8 8)) (.s 15 78) (.g 4 15 8)) (.s 11 78) (.g 4 11 8)) (.g 4 38 4)))
  (.g 6 49 4))) (.g 8 49 4)) (.g 4 49 4))) (.g 4 47 4)) (.n 82 (.n 83 (.s 1 82) (.s 39 44) (.n 41
  (.s 41 41) (.s 2 39) (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 81 (.s 1 81) (.n 85 (.s 1 85) (.n 79 (.s
  3 79) (.s 2 79) (.n 91 (.s 3 88) (.s 6 85) (.n 11 (.n 14 (.s 3 11) (.n 12 (.s 1 11) (.s 2 10)
  (.n 16 (.s 5 11) (.s 2 14) (.n 22 (.s 11 11) (.s 22 22) (.n 25 (.n 29 (.n 33 (.n 62 (.s 29 33)
  (.n 66 (.s 33 33) (.n 27 (.n 52 (.s 25 27) (.s 10 52) (.g 4 12 4)) (.s 27 39) (.g 16 27 4)) (.g
  8 22 4)) (.g 4 22 4)) (.s 6 33) (.g 22 33 4)) (.s 10 29) (.g 22 29 4)) (.s 14 25) (.g 22 25
  4))))) (.g 14 41 4)) (.n 9 (.n 13 (.n 14 (.s 1 13) (.n 12 (.s 1 12) (.s 2 10) (.n 16 (.s 3 13)
  (.s 2 14) (.n 22 (.s 9 13) (.s 11 11) (.n 21 (.n 29 (.n 33 (.n 70 (.n 62 (.s 29 33) (.n 35 (.s
  35 35) (.n 27 (.n 48 (.s 21 27) (.s 14 48) (.g 4 8 4)) (.s 27 35) (.g 16 27 4)) (.g 8 35 4)) (.g
  4 22 4)) (.s 11 70) (.g 12 22 4)) (.s 6 33) (.g 22 33 4)) (.s 10 29) (.g 22 29 4)) (.s 10 11)
  (.g 21 22 4))))) (.g 14 41 4)) (.s 2 11) (.g 13 42 4)) (.s 2 9) (.g 9 42 4)) (.g 4 11 8)))) (.g
  8 41 4)) (.g 4 41 4)) (.g 10 41 4)) (.g 6 41 4)))) (.s 39 43) (.g 4 42 4)) (.n 83 (.s 3 83) (.n
  81 (.s 5 81) (.s 2 81) (.n 6 (.s 1 5) (.n 12 (.n 7 (.s 5 7) (.n 9 (.s 3 9) (.s 2 7) (.g 9 42 4))
  (.g 7 8 8)) (.s 6 6) (.g 12 39 4)) (.g 6 39 4))) (.g 8 39 4))

def tree11_94_60 : Tree :=
  .n 43 (.n 48 (.s 5 43) (.n 86 (.s 43 43) (.n 84 (.n 46 (.s 3 43) (.s 2 44) (.n 6 (.s 1 5) (.n 80
  (.n 38 (.s 5 38) (.s 6 38) (.n 37 (.s 37 43) (.n 81 (.s 1 80) (.s 37 44) (.n 41 (.s 41 43) (.n
  85 (.s 1 84) (.s 37 48) (.n 45 (.s 43 45) (.s 41 45) (.g 4 45 4))) (.g 4 41 4))) (.n 77 (.s 3
  77) (.n 81 (.s 1 80) (.n 75 (.s 5 75) (.s 2 75) (.n 83 (.s 1 83) (.s 2 81) (.n 9 (.n 10 (.s 1 9)
  (.n 52 (.s 9 43) (.n 87 (.s 1 87) (.s 6 81) (.n 14 (.s 5 9) (.n 7 (.n 12 (.s 3 9) (.s 2 10) (.n
  92 (.n 85 (.s 1 84) (.n 34 (.s 9 34) (.s 10 34) (.n 91 (.s 1 91) (.s 6 85) (.n 18 (.s 9 9) (.n
  16 (.s 7 9) (.s 2 14) (.n 68 (.n 25 (.s 25 43) (.s 25 52) (.n 22 (.n 65 (.s 3 65) (.n 13 (.s 9
  13) (.s 13 52) (.g 13 34 4)) (.g 4 25 4)) (.s 22 22) (.g 22 25 4))) (.s 18 68) (.g 16 16 4)))
  (.g 18 37 4)))) (.g 12 37 4)) (.s 6 86) (.g 8 12 8))) (.s 7 7) (.g 4 8 7)) (.g 14 37 4))) (.g 8
  8 4)) (.g 10 37 4)) (.s 9 77) (.g 9 38 4)))) (.g 8 37 4)) (.g 4 37 4)))) (.s 6 80) (.g 4 4 8))
  (.g 4 6 4))) (.s 2 84) (.g 4 8 8)) (.g 8 42 4)) (.g 4 8 4)) (.n 86 (.n 87 (.s 1 86) (.s 43 44)
  tree11_94_59) (.s 43 43) (.g 8 42 4)) (.n 83 (.s 5 83) (.n 87 (.s 1 87) (.n 85 (.s 3 85) (.s 2
  83) (.n 6 (.s 1 5) (.n 89 (.s 1 88) (.s 2 87) (.n 10 (.s 5 5) (.n 93 (.s 5 88) (.s 6 87) (.n 35
  (.n 53 (.s 35 53) (.n 9 (.n 14 (.s 5 9) (.n 30 (.s 5 30) (.s 14 30) (.n 70 (.s 35 35) (.n 13 (.n
  17 (.n 12 (.s 1 12) (.s 2 10) (.n 56 (.n 16 (.s 1 16) (.s 2 14) (.n 68 (.n 33 (.s 33 35) (.n 19
  (.n 37 (.s 19 37) (.s 33 37) (.g 12 37 4)) (.s 14 19) (.g 19 30 4)) (.g 16 33 4)) (.s 2 68) (.g
  16 16 4))) (.s 14 56) (.g 8 12 4))) (.s 17 53) (.g 4 17 8)) (.s 13 70) (.g 4 13 8)) (.g 4 30
  4))) (.g 14 43 4)) (.s 9 44) (.g 4 9 8)) (.g 4 53 4)) (.n 45 (.n 48 (.s 3 45) (.s 35 48) (.g 4 8
  4)) (.s 10 35) (.g 4 45 4)) (.n 22 (.n 11 (.s 11 11) (.n 17 (.s 5 17) (.s 6 11) (.g 4 17 8)) (.g
  11 42 4)) (.s 22 22) (.g 22 35 4)))) (.g 10 43 4))) (.g 6 43 4))) (.g 8 43 4)) (.g 4 43 4))

def tree11_94_61 : Tree :=
  .n 3 (.n 88 (.n 42 (.n 46 (.s 42 46) (.s 2 44) (.n 6 (.s 1 5) (.n 8 (.s 3 5) (.s 2 6) (.n 84 (.s
  42 42) tree11_94_58 (.g 4 8 8))) (.g 4 6 4))) (.s 2 42) (.n 8 (.s 3 5) (.n 6 (.s 1 5) (.s 2 6)
  (.n 46 (.n 10 (.s 5 5) (.s 2 8) (.n 52 (.n 11 (.n 16 (.s 5 11) (.s 8 8) (.n 22 (.s 11 11) (.s 22
  22) (.n 92 (.s 46 46) (.n 48 (.n 94 (.s 46 48) (.s 2 92) (.g 16 42 4)) (.s 44 48) (.g 6 6 4))
  (.g 16 22 6)))) (.n 55 (.s 3 52) (.s 11 44) (.n 9 (.n 13 (.n 16 (.s 3 13) (.s 8 8) (.n 22 (.s 9
  13) (.s 11 11) (.n 92 (.s 46 46) (.n 48 (.n 94 (.s 46 48) (.s 2 92) (.g 16 42 4)) (.s 44 48) (.g
  6 6 4)) (.g 16 22 6)))) (.s 2 11) (.g 6 13 4)) (.s 2 9) (.g 9 10 4))) (.n 51 (.s 1 51) (.n 53
  (.s 1 52) (.s 2 51) (.g 6 11 4)) (.g 4 11 4))) (.s 8 44) (.g 6 10 4))) (.s 2 44) (.g 4 6 4)))
  tree11_94_60)) (.s 44 44) (.n 8 (.s 3 5) (.n 6 (.s 1 5) (.s 2 6) (.n 10 (.s 5 5) (.s 2 8) (.n 52
  (.n 26 (.s 26 26) (.n 24 (.n 28 (.s 24 28) (.s 2 26) (.g 6 28 6)) (.s 2 24) (.g 10 24 6)) (.g 26
  26 4)) (.s 8 44) (.g 6 10 4)))) (.g 8 8 8))) (.n 6 (.s 1 5) (.s 3 3) (.n 46 (.n 63 (.n 62 (.s 1
  62) (.n 64 (.s 1 63) (.s 2 62) (.g 4 6 6)) (.g 4 4 6)) (.n 66 (.n 61 (.s 5 61) (.s 2 61) (.n 65
  (.s 1 65) (.s 2 63) (.n 23 (.s 23 23) (.n 21 (.n 25 (.s 21 25) (.s 2 23) (.g 4 25 4)) (.s 2 21)
  (.g 4 21 4)) (.g 6 23 4)))) (.s 3 63) (.g 6 6 6)) (.n 23 (.s 23 23) (.n 21 (.n 25 (.s 21 25) (.s
  2 23) (.n 67 (.s 21 46) (.s 23 44) (.g 6 25 4))) (.s 2 21) (.g 6 21 4)) (.g 4 23 4))) (.s 2 44)
  (.g 4 6 4))) (.n 42 (.n 43 (.s 1 42) (.n 41 (.s 1 41) (.s 2 41) (.n 10 (.s 5 5) (.n 33 (.n 34
  (.s 1 33) (.s 10 34) (.g 3 4 3)) (.s 10 33) (.g 3 3 3)) (.g 4 10 3))) (.g 3 4 4)) (.s 2 42) (.g
  3 3 4))

def tree11_94_62 : Tree :=
  .n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 5) (.n 6 (.s 3 3) (.n 50 (.n 11 (.s 3 8) (.s 2 9) (.n
  51 (.s 1 50) (.n 58 (.s 8 50) (.n 53 (.s 3 50) (.s 2 51) (.n 10 (.n 13 (.s 3 10) (.n 71 (.n 74
  (.s 3 71) (.n 18 (.s 8 10) (.s 5 13) (.n 61 (.s 10 61) (.s 13 61) (.g 7 18 4))) (.g 4 7 7)) (.s
  13 58) (.g 4 4 7)) (.g 4 13 4)) (.s 5 5) (.g 7 10 4))) (.g 11 11 4)) (.g 4 11 4))) (.s 6 44) (.g
  7 7 4)) (.g 6 7 4))) (.g 4 9 4)) (.n 6 (.s 3 3) (.s 2 6) (.n 7 (.n 46 (.n 10 (.s 3 7) (.s 2 8)
  (.n 52 (.n 15 (.n 16 (.s 1 15) (.s 8 8) (.n 22 (.s 7 15) (.s 22 22) (.n 92 (.s 46 46) (.n 48 (.n
  94 (.s 46 48) (.s 2 92) (.n 36 (.n 24 (.s 24 24) (.n 29 (.s 7 29) (.s 5 24) (.g 29 29 4)) (.g 16
  24 6)) (.s 8 36) (.g 22 36 4))) (.s 44 48) (.g 6 6 4)) (.g 16 22 6)))) (.n 23 (.s 23 23) (.s 8
  15) (.n 59 (.s 7 52) (.s 15 44) (.n 13 (.n 17 (.n 65 (.s 13 52) (.n 63 (.s 17 46) (.s 2 63) (.g
  4 23 4)) (.g 6 23 4)) (.s 2 15) (.g 6 17 4)) (.s 2 13) (.g 10 13 4)))) (.n 55 (.s 3 52) (.n 50
  (.n 57 (.s 7 50) (.s 2 55) (.g 6 15 4)) (.s 5 50) (.g 4 10 4)) (.g 4 15 4))) (.s 8 44) (.g 6 10
  4))) (.s 2 44) (.g 4 6 4)) (.s 2 5) (.g 6 7 4))) (.n 88 (.n 89 (.s 1 88) (.n 87 (.s 1 87) (.s 2
  87) (.n 7 (.n 91 (.s 3 88) (.s 2 89) (.n 6 (.s 1 6) (.n 11 (.n 10 (.s 1 10) (.s 5 5) (.n 45 (.n
  50 (.n 43 (.s 7 43) (.n 48 (.s 3 45) (.s 5 43) (.g 4 8 4)) (.g 8 43 4)) (.s 6 44) (.g 4 10 4))
  (.s 44 45) (.g 10 45 4))) (.s 5 6) (.g 4 11 8)) (.g 6 49 4))) (.s 2 5) (.g 7 8 8))) (.g 4 49 4))
  (.s 44 44) (.g 8 8 8))

def tree11_94_63 : Tree :=
  .n 33 (.n 42 (.s 9 33) (.s 2 42) (.n 6 (.n 3 (.s 3 3) (.n 5 (.n 11 (.s 5 6) (.n 14 (.s 5 9) (.s
  3 11) (.g 1 4 1)) (.g 1 1 1)) (.s 2 3) (.g 1 5 4)) (.g 3 3 4)) (.n 3 (.n 38 (.n 5 (.s 5 33) (.n
  41 (.s 3 38) (.n 11 (.n 82 (.n 14 (.s 3 11) (.n 79 (.s 3 79) (.n 93 (.s 11 82) (.s 14 79) (.g 42
  42 1)) (.g 1 42 4)) (.g 1 4 1)) (.s 41 41) (.g 4 42 4)) (.s 5 6) (.g 1 1 1)) (.g 1 4 4)) (.g 1 5
  4)) (.s 6 38) (.g 1 1 4)) (.s 3 3) (.g 3 3 4)) (.n 46 (.n 55 (.s 9 46) (.n 11 (.n 57 (.s 11 46)
  (.s 2 55) (.g 6 42 1)) (.s 11 44) (.g 1 1 1)) (.g 4 42 1)) (.s 2 44) (.g 4 6 4)))) (.n 11 (.n 22
  (.s 11 11) (.s 22 22) (.n 35 (.n 46 (.s 11 35) (.s 2 44) (.n 77 (.n 86 (.s 9 77) (.n 53 (.n 62
  (.s 9 53) (.n 42 (.s 11 42) (.s 2 42) (.n 29 (.n 6 (.s 6 29) (.n 38 (.s 9 29) (.s 6 38) (.g 1 1
  4)) (.g 4 6 4)) (.s 29 33) (.g 4 29 1))) (.g 4 22 4)) (.s 33 53) (.g 22 22 1)) (.g 4 46 4)) (.s
  33 44) (.g 22 46 1))) (.s 2 33) (.g 4 22 1))) (.s 11 33) (.g 1 1 1)) (.n 46 (.n 23 (.s 23 23)
  (.n 3 (.n 12 (.s 3 9) (.n 11 (.n 14 (.s 3 11) (.s 2 12) (.g 1 4 1)) (.s 11 12) (.g 1 1 1)) (.g
  12 12 1)) (.n 20 (.n 11 (.s 9 11) (.n 12 (.n 14 (.n 26 (.s 12 14) (.s 3 23) (.n 88 (.n 66 (.s 20
  46) (.n 68 (.s 20 68) (.s 2 66) (.g 26 33 1)) (.g 4 26 4)) (.s 44 44) (.g 26 26 4))) (.s 3 11)
  (.g 1 4 1)) (.s 11 12) (.g 12 12 1)) (.g 1 1 1)) (.s 3 20) (.g 4 20 1)) (.g 3 3 3)) (.g 1 23 1))
  (.s 2 44) (.g 4 33 1))

def tree11_94_64 : Tree :=
  .n 1 (.n 5 tree11_94_61 (.n 3 (.n 49 (.n 46 (.s 3 46) (.s 2 44) (.n 6 (.s 3 3) (.n 50 (.s 1 49)
  (.s 6 44) (.n 7 (.n 10 (.s 3 7) (.s 5 5) (.g 4 10 4)) (.s 2 5) (.g 7 7 4))) (.g 4 6 4))) (.s 5
  44) tree11_94_62) (.s 2 3) (.n 42 (.n 43 (.s 1 42) (.n 41 (.s 1 41) (.s 2 41) (.n 7 (.n 10 (.n
  11 (.s 1 10) (.n 49 (.s 7 42) (.s 5 44) (.n 9 (.s 1 9) (.s 2 9) (.g 4 9 4))) (.g 3 11 3)) (.s 5
  5) (.g 4 10 3)) (.s 2 5) (.g 7 7 3))) (.g 3 4 4)) (.s 2 42) (.g 3 3 4))) (.n 46 (.n 45 (.s 1 45)
  (.n 47 (.s 1 46) (.s 2 45) (.n 88 (.n 87 (.s 1 87) (.n 42 (.s 42 46) (.s 2 42) (.n 89 (.s 1 88)
  (.s 2 87) (.n 22 (.n 11 (.s 11 11) (.n 9 (.n 55 (.s 9 46) (.s 11 44) (.g 5 5 5)) (.s 2 9) (.g 4
  4 9)) (.g 11 42 4)) (.s 22 22) (.g 22 22 5)))) (.g 4 47 4)) (.s 44 44) (.g 5 47 4))) (.g 4 5 4))
  (.s 2 44) (.g 5 5 4))) (.s 1 1) (.n 9 tree11_94_63 (.n 11 (.n 22 (.s 11 11) (.s 22 22) (.n 35
  (.n 53 (.n 18 (.s 18 35) (.s 9 9) (.n 88 (.s 35 53) (.s 44 44) (.n 7 (.n 14 (.s 7 7) (.n 28 (.s
  7 28) (.s 14 14) (.g 1 18 1)) (.g 1 4 1)) (.s 2 7) (.g 7 18 7)))) (.s 9 44) (.g 22 22 1)) (.s 9
  35) (.g 4 22 1))) (.s 2 9) (.g 1 1 1)) (.n 22 (.n 46 (.n 11 (.s 11 11) (.n 3 (.n 19 (.s 3 19)
  (.n 49 (.s 3 46) (.n 17 (.n 38 (.n 14 (.s 3 14) (.n 25 (.s 3 22) (.s 11 14) (.n 8 (.s 8 38) (.s
  8 11) (.g 8 8 1))) (.g 1 4 1)) (.s 11 38) (.g 1 1 4)) (.s 2 17) (.g 4 4 1)) (.g 4 9 4)) (.g 1 9
  1)) (.n 14 (.n 41 (.n 19 (.s 19 22) (.n 27 (.s 14 27) (.n 17 (.n 38 (.n 8 (.s 8 14) (.s 3 8) (.n
  21 (.s 17 21) (.s 2 19) (.g 4 8 1))) (.s 11 27) (.g 1 1 4)) (.s 2 17) (.g 4 4 1)) (.g 9 9 1))
  (.g 1 9 1)) (.s 3 41) (.g 1 4 4)) (.s 3 11) (.g 1 4 1)) (.n 13 (.n 33 (.s 13 33) (.s 11 33) (.g
  3 3 3)) (.s 2 11) (.g 1 3 1))) (.g 1 1 1)) (.s 2 44) (.g 1 9 4)) (.s 22 22) (.g 4 9 1)))

def tree11_94_65 : Tree :=
  .n 4 (.n 8 (.s 4 4) (.n 10 (.n 6 (.s 4 6) (.s 2 6) (.n 74 tree11_94_33 (.n 66 (.n 76 (.s 10 66)
  (.s 2 74) (.n 16 (.n 82 (.s 16 66) (.s 8 74) (.n 14 (.s 4 10) (.n 7 (.n 11 (.s 4 7) (.n 12 (.s 4
  12) (.s 2 12) (.n 72 (.n 88 (.s 16 72) (.s 14 74) (.n 28 (.n 17 (.s 7 10) (.n 3 (.s 3 4) (.s 3
  8) (.n 1 (.n 15 (.s 1 15) (.s 2 15) (.n 57 (.n 58 (.s 1 57) (.n 75 (.n 85 (.s 10 75) (.s 11 74)
  (.n 29 (.s 1 28) (.s 29 29) (.g 29 29 3))) (.s 17 58) (.g 6 15 6)) (.g 3 58 3)) (.s 17 57) (.g
  15 15 3))) (.s 1 1) (.g 3 76 1))) (.g 17 17 6)) (.s 14 14) (.g 6 28 6))) (.s 2 72) (.g 6 12 6)))
  (.g 11 11 6)) (.s 7 7) (.g 6 7 7)) (.g 14 14 6))) (.s 8 8) (.g 6 16 6))) (.s 8 66) (.g 6 6 6))
  (.n 14 (.s 4 10) tree11_94_34 (.g 6 14 6)))) (.s 2 8) (.n 6 (.n 5 (.n 1 (.s 1 4) (.s 1 1) (.n 11
  (.s 5 6) (.n 3 (.s 3 3) (.s 3 8) (.n 13 (.n 9 (.s 4 5) (.s 2 9) (.n 19 (.s 6 13) (.s 8 11) (.g 1
  9 1))) (.s 2 11) (.g 1 3 1))) (.g 1 1 1))) (.n 3 (.s 3 3) (.s 2 3) tree11_94_35) tree11_94_41)
  (.s 2 6) (.n 70 (.n 66 (.s 4 66) (.n 74 (.s 4 70) (.s 8 66) (.g 10 10 6)) (.g 6 6 6))
  tree11_94_42 (.g 6 10 6)))) (.n 1 tree11_94_45 (.s 1 1) (.n 18 tree11_94_46 tree11_94_47 (.g 1 8
  1)))) (.s 2 2) (.n 44 (.n 1 tree11_94_56 (.s 1 1) tree11_94_57) tree11_94_64 (.g 4 4 4))

def tree11_94_66 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 16 (.s 6 10) (.s 5 11) (.n 39 (.s 6 33) (.s 5 39) (.n 1 (.n 21 (.s 1
  21) (.n 23 (.s 1 22) (.s 21 23) (.n 3 (.s 3 3) (.n 43 (.s 10 33) (.n 14 (.n 36 (.s 14 22) (.n 57
  (.n 35 (.s 22 35) (.n 32 (.s 1 32) (.s 3 32) (.n 7 (.s 1 6) (.s 7 36) (.g 7 7 2))) (.g 2 35 2))
  (.s 21 36) (.g 16 23 2)) (.g 2 16 2)) (.s 3 11) (.g 14 23 2)) (.g 2 23 2)) (.g 2 3 2))) (.g 16
  21 2)) (.n 4 (.s 4 6) (.s 1 4) (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.s 1 11) (.n 32 (.s 10 22) (.n 21
  (.n 35 (.n 15 (.s 6 15) (.n 25 (.s 10 25) (.n 17 (.n 7 (.s 7 10) (.s 7 25) (.g 7 12 4)) (.s 15
  17) (.g 4 17 2)) (.g 12 25 2)) (.g 4 15 4)) (.s 3 32) (.g 2 35 2)) (.s 11 21) (.g 16 21 2)) (.g
  2 12 2))) (.g 3 16 4))) (.n 12 (.s 6 6) (.n 23 (.s 10 23) (.s 11 12) (.g 23 23 1)) (.g 1 2
  1))))) (.g 5 5 5)) (.n 5 (.n 1 (.s 1 5) (.s 1 10) (.n 20 (.n 21 (.n 12 (.s 6 6) (.n 13 (.s 13
  20) (.n 54 (.s 21 33) (.s 10 44) (.n 3 (.s 3 3) (.s 3 10) (.n 25 (.s 5 20) (.s 12 13) (.g 2 25
  3)))) (.g 2 2 1)) (.g 1 2 1)) (.s 10 11) (.g 1 2 2)) (.s 10 10) (.g 1 1 2))) (.s 5 5) (.g 5 5
  5)) (.n 27 (.s 6 27) (.n 38 (.n 5 (.s 5 33) (.n 16 (.s 6 16) (.s 5 11) (.n 71 (.s 33 38) (.s 27
  44) (.n 32 (.s 6 32) (.s 5 27) (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 30 (.n 7 (.n 36 (.s 6 30) (.n
  39 (.s 6 33) (.s 3 36) (.n 14 (.s 7 7) (.s 3 11) (.g 14 39 2))) (.g 2 16 2)) (.s 5 7) (.g 7 7
  2)) (.s 3 27) (.g 2 10 2)) (.g 2 12 2)) (.g 2 3 3))))) (.g 5 5 5)) (.s 11 27) (.g 10 10 2)) (.g
  10 27 2))

def tree11_94_67 : Tree :=
  .n 4 (.n 26 (.s 4 22) (.n 37 (.s 4 33) (.s 11 26) (.n 13 (.n 92 (.n 35 (.s 13 22) (.n 79 (.s 13
  79) (.s 35 44) (.g 6 55 2)) (.g 2 35 2)) (.s 26 66) (.g 37 37 2)) (.s 13 13) (.g 6 13 2))) (.g 2
  6 2)) (.n 62 (.n 31 (.s 31 31) (.n 35 (.n 40 (.s 22 40) (.s 4 40) (.n 20 (.n 27 (.s 27 35) (.s 4
  27) (.n 7 (.n 10 (.s 10 10) (.n 26 (.s 7 26) (.n 5 (.n 30 (.s 5 30) (.s 4 26) (.g 6 6 2)) (.s 5
  5) (.g 5 5 5)) (.g 2 6 2)) (.g 10 27 2)) (.s 4 7) (.g 2 7 2))) (.s 11 20) (.g 2 20 2))) (.s 4
  31) (.g 2 35 2)) (.g 6 31 2)) (.s 4 62) (.g 2 6 6)) (.n 13 (.n 35 (.s 13 22) (.n 46 (.s 13 33)
  (.s 11 35) (.g 4 6 4)) (.g 2 35 2)) (.n 24 (.n 26 (.n 31 (.n 46 (.s 22 24) (.n 48 (.s 22 26) (.n
  5 (.s 5 26) (.n 62 (.s 31 31) (.n 64 (.s 31 33) (.n 35 (.n 75 (.n 42 (.s 33 42) (.n 40 (.s 35
  40) (.n 53 (.s 22 31) (.s 5 48) (.n 29 (.n 58 (.s 29 29) (.n 60 (.s 29 31) (.n 30 (.n 15 (.s 15
  15) (.n 28 (.n 57 (.s 22 35) (.s 5 57) (.n 37 (.n 1 (.s 1 28) (.n 59 (.s 22 37) (.s 1 58) (.n 21
  (.n 39 (.n 3 (.s 3 21) (.n 51 (.s 21 30) (.s 3 48) (.n 71 (.n 61 (.s 22 39) (.s 1 60) (.n 41 (.s
  30 41) (.s 1 40) (.g 2 41 2))) (.s 5 66) (.g 2 51 2))) (.g 2 3 6)) (.s 1 39) (.g 2 39 2)) (.s 21
  21) (.g 2 21 4))) (.g 1 2 6)) (.s 5 37) (.g 2 37 2))) (.s 13 15) (.g 4 6 2)) (.g 2 15 4)) (.s 30
  30) (.g 6 6 2)) (.g 2 4 6)) (.g 2 2 6)) (.s 11 29) (.g 6 29 2))) (.g 2 2 4)) (.g 2 4 4)) (.s 11
  64) (.g 2 55 2)) (.s 11 35) (.g 2 35 2)) (.g 4 6 6)) (.g 2 6 6)) (.g 4 6 5)) (.g 6 6 4)) (.g 4 6
  4)) (.s 13 31) (.g 6 31 2)) (.s 13 13) (.g 2 6 2)) (.s 11 13) (.g 2 4 2)) (.g 6 13 4))

def tree11_94_68 : Tree :=
  .n 88 (.n 6 (.s 3 3) (.n 17 (.s 5 17) (.s 6 11) (.n 8 (.s 3 5) (.n 52 (.n 36 (.s 36 52) (.s 8
  36) (.n 55 (.s 3 52) (.s 11 44) (.n 4 (.n 1 (.s 1 3) (.n 9 (.s 4 5) (.s 1 8) (.g 9 9 2)) (.g 1
  17 2)) (.s 4 4) (.g 4 33 2)))) (.s 8 44) (.g 17 17 2)) (.n 91 (.s 3 88) (.n 85 (.s 3 85) (.s 6
  85) (.n 50 (.n 53 (.s 3 50) (.n 9 (.n 59 (.s 9 50) (.s 6 53) (.g 8 33 2)) (.s 9 44) (.g 2 2 9))
  (.g 2 33 2)) (.s 6 44) (.g 17 50 2))) (.g 2 17 8)))) (.n 66 (.s 22 66) (.n 93 (.s 5 88) (.n 27
  (.s 5 22) (.s 27 66) (.n 83 (.s 5 83) (.n 72 (.n 10 (.s 5 5) (.s 10 83) (.n 94 (.s 22 72) (.s 11
  83) (.g 2 2 10))) (.s 11 72) (.g 27 27 2)) (.g 2 27 6))) (.g 6 33 6)) (.g 6 6 6))) (.s 44 44)
  (.n 8 (.s 3 5) (.n 19 (.s 3 19) (.s 8 11) (.n 4 (.n 1 (.s 1 3) (.n 7 (.s 3 4) (.s 1 7) (.n 18
  (.s 4 18) (.n 27 (.s 5 22) (.n 35 (.n 70 (.s 35 35) (.n 9 (.s 4 5) (.s 1 8) (.n 16 (.n 29 (.n 81
  (.n 51 (.s 16 35) (.n 34 (.s 5 29) (.n 85 (.s 4 81) (.s 34 51) (.g 2 2 9)) (.g 7 9 2)) (.g 19 51
  2)) (.s 11 70) (.g 9 9 7)) (.s 11 18) (.g 2 9 2)) (.s 8 8) (.g 9 16 7))) (.g 19 33 2)) (.s 8 27)
  (.g 35 35 2)) (.g 2 7 2)) (.g 7 18 7))) (.n 52 (.n 9 (.s 4 5) (.n 47 (.s 5 47) (.n 56 (.s 4 52)
  (.s 9 47) (.g 19 19 2)) (.g 19 19 1)) (.g 1 9 1)) (.s 8 44) (.g 1 33 2))) (.s 4 4) (.g 19 33
  4))) (.g 8 8 8))

def tree11_94_69 : Tree :=
  .n 21 (.n 1 (.s 1 21) (.n 42 (.s 21 21) (.n 53 (.n 84 (.n 32 (.s 21 32) (.n 43 (.s 21 22) (.s 1
  42) (.n 75 (.s 22 53) (.n 31 (.s 22 31) (.s 1 31) (.n 74 (.s 21 53) (.s 1 74) (.n 6 (.n 28 (.s 6
  22) (.n 25 (.n 46 (.s 21 25) (.n 23 (.n 61 (.s 23 61) (.n 62 (.s 22 62) (.s 1 61) (.n 4 (.s 4
  21) (.s 1 3) (.g 12 14 4))) (.g 12 31 2)) (.s 23 23) (.g 2 23 2)) (.g 14 14 2)) (.s 3 25) (.g 25
  31 2)) (.g 28 28 2)) (.s 3 3) (.g 6 14 6)))) (.g 14 43 2))) (.g 2 12 2)) (.s 42 42) (.g 33 33
  2)) (.s 11 42) (.g 2 33 2)) (.g 12 12 2)) (.g 1 2 1)) (.n 32 (.n 42 (.n 65 (.n 84 (.s 42 42) (.n
  63 (.n 10 (.s 10 22) (.s 10 11) (.n 40 (.n 23 (.s 23 40) (.s 21 23) (.n 43 (.s 22 43) (.n 64 (.s
  22 42) (.s 21 43) (.g 23 23 2)) (.g 2 23 2))) (.s 40 44) (.g 10 12 2))) (.s 21 63) (.g 12 33 2))
  (.g 33 33 2)) (.s 21 44) (.g 14 33 2)) (.s 21 21) (.g 12 12 2)) (.s 11 21) (.g 2 12 2)) (.n 41
  (.n 63 (.s 22 41) (.n 60 (.n 19 (.s 19 22) (.s 19 44) (.n 4 (.n 56 (.s 4 56) (.n 53 (.n 49 (.s 4
  49) (.n 46 (.n 42 (.s 4 42) (.n 39 (.n 8 (.s 4 4) (.s 3 8) (.n 7 (.s 7 39) (.s 7 42) (.g 7 8
  2))) (.s 3 39) (.g 2 19 2)) (.g 12 12 2)) (.s 3 46) (.g 14 14 2)) (.g 12 19 2)) (.s 3 53) (.g 2
  33 2)) (.g 19 19 2)) (.n 1 (.n 42 (.s 1 41) (.n 39 (.n 46 (.n 40 (.s 1 39) (.s 4 40) (.n 8 (.n
  49 (.s 8 41) (.n 59 (.s 1 59) (.s 4 59) (.n 5 (.s 5 41) (.s 5 44) (.g 2 12 5))) (.g 12 19 2))
  (.s 3 8) (.g 8 14 2))) (.s 4 42) (.g 14 14 2)) (.s 3 39) (.g 2 19 2)) (.g 12 12 2)) (.s 1 3) (.g
  1 2 1)) (.n 52 (.n 74 (.s 22 52) (.s 11 63) (.g 19 19 4)) (.s 11 52) (.g 2 14 4)))) (.s 3 60)
  (.g 21 21 2)) (.g 12 33 2)) (.s 3 41) (.g 2 21 2))

def tree11_94_70 : Tree :=
  .n 14 (.n 8 (.s 8 14) (.s 3 8) (.n 88 (.n 7 (.s 7 7) (.n 28 (.s 14 14) (.n 4 (.n 84 (.s 4 84)
  (.n 10 (.s 4 10) (.s 3 7) (.n 92 (.s 4 88) (.n 18 (.s 4 14) (.s 7 11) (.n 46 (.n 42 (.s 4 42)
  (.s 42 42) (.n 6 (.n 16 (.s 6 16) (.s 16 28) (.g 8 16 2)) (.s 3 3) (.g 6 18 2))) (.s 46 46) (.g
  10 18 2))) (.g 10 10 8))) (.g 33 33 2)) (.s 3 4) (.n 55 (.n 77 (.s 22 55) (.n 41 (.s 14 41) (.s
  3 41) (.n 21 (.n 1 (.s 1 21) (.n 76 (.s 21 55) (.s 1 76) (.g 2 2 8)) (.g 1 4 4)) (.s 7 21) (.g 2
  21 2))) (.g 8 33 4)) (.s 11 44) (.g 4 33 2))) (.g 2 8 2)) (.g 7 8 2)) (.s 44 44) (.g 8 8 8)))
  (.s 3 11) (.n 12 (.n 34 (.s 12 22) (.n 6 (.s 6 6) (.s 3 3) (.n 10 (.s 10 12) (.s 10 34) (.n 78
  (.n 66 (.s 12 66) (.n 1 (.n 13 (.s 1 12) (.n 53 (.n 57 (.n 65 (.s 12 53) (.n 58 (.s 1 57) (.n 62
  (.n 61 (.s 1 61) (.s 3 58) (.g 10 33 2)) (.s 3 62) (.g 2 6 6)) (.g 2 2 6)) (.g 14 33 2)) (.s 13
  44) (.g 6 33 2)) (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.n 65 (.n 13 (.s 13 65) (.n 53 (.s 12 53)
  (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.s 1 65) (.g 14 33 2)) (.g 10 14 1)) (.g 2 10 6)) (.s 34
  44) (.g 10 14 6)))) (.g 2 14 2)) (.n 1 (.n 23 (.s 1 22) (.s 11 12) (.n 55 (.n 56 (.s 1 55) (.s
  12 44) (.n 15 (.n 24 (.n 46 (.s 22 24) (.n 34 (.n 43 (.n 19 (.s 15 19) (.n 65 (.s 22 43) (.s 19
  46) (.g 14 33 2)) (.g 19 19 2)) (.s 3 43) (.g 2 23 2)) (.s 12 34) (.g 2 14 2)) (.g 14 14 2)) (.s
  12 12) (.g 14 24 2)) (.s 3 12) (.g 15 23 2))) (.s 11 44) (.g 14 23 2))) (.s 1 11) (.g 1 14 2))
  tree11_94_69)

def tree11_94_71 : Tree :=
  .n 33 (.n 55 (.s 22 33) (.s 11 44) (.n 6 tree11_94_66 (.n 5 (.n 17 (.s 5 17) (.s 6 11) (.n 38
  (.s 5 33) (.s 6 38) (.n 3 (.n 10 (.s 5 5) (.n 4 (.n 18 (.s 4 18) (.n 1 (.s 1 3) (.s 1 10) (.n 7
  (.s 3 4) (.s 7 11) (.g 1 7 1))) (.g 2 18 2)) (.s 4 6) (.g 2 17 4)) (.g 10 10 2)) (.s 3 3) (.g 3
  17 2)))) (.s 5 6) (.g 5 5 5)) (.n 66 (.s 33 33) tree11_94_67 (.g 6 6 6)))) (.s 11 33) (.n 3 (.n
  5 tree11_94_68 (.n 6 (.s 3 3) (.s 5 6) (.n 4 (.n 26 (.s 4 22) (.n 13 (.n 9 (.s 4 9) (.n 53 (.n
  57 (.s 4 53) (.n 66 (.s 13 53) (.s 9 57) (.g 6 6 6)) (.g 6 33 2)) (.s 9 44) (.g 2 33 2)) (.g 6 9
  2)) (.s 13 13) (.g 2 13 2)) (.g 2 6 2)) (.n 9 (.n 13 (.s 9 13) (.n 57 (.n 66 (.s 9 57) (.n 53
  (.n 62 (.s 9 53) (.s 4 62) (.g 2 6 6)) (.s 13 53) (.g 2 33 2)) (.g 6 6 6)) (.s 13 44) (.g 6 33
  2)) (.g 2 13 2)) (.s 4 5) (.g 6 9 2)) (.n 55 (.n 58 (.s 3 55) (.n 53 (.n 75 (.s 22 53) (.n 64
  (.n 9 (.s 9 55) (.n 66 (.n 84 (.n 13 (.s 13 53) (.n 62 (.s 22 62) (.s 13 62) (.g 2 6 6)) (.g 2
  13 2)) (.s 9 75) (.g 33 33 2)) (.s 9 66) (.g 6 6 6)) (.g 6 9 2)) (.s 11 64) (.g 4 6 6)) (.g 6 33
  4)) (.s 5 53) (.g 2 33 2)) (.g 2 2 6)) (.s 11 44) (.g 4 33 2)))) (.n 55 (.n 25 (.s 3 22) (.n 52
  (.s 3 52) (.n 19 (.s 3 19) (.s 19 25) (.n 69 (.n 66 (.s 3 66) (.n 77 (.s 22 55) (.s 11 66) (.n
  26 (.n 27 (.n 13 (.s 13 13) (.n 53 (.s 26 27) (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.s 25 27)
  (.g 5 27 5)) (.s 26 26) (.g 26 33 2))) (.g 2 19 5)) (.s 25 44) (.g 5 19 5))) (.g 2 5 5)) (.g 2 5
  2)) (.s 11 44) (.g 5 5 5))) tree11_94_70 (.g 3 3 3))

def tree11_94_72 : Tree :=
  .n 9 (.s 9 22) (.n 53 (.s 22 31) (.s 9 44) (.n 71 (.s 31 40) (.s 9 62) (.n 35 (.n 3 (.n 6 (.s 3
  3) (.n 38 (.s 3 35) (.s 6 38) (.g 2 18 2)) (.g 6 11 6)) (.n 47 (.n 82 (.s 35 47) (.n 38 (.n 73
  (.s 35 38) (.s 9 73) (.g 2 53 2)) (.s 38 44) (.g 2 18 2)) (.g 11 53 2)) (.s 3 44) (.g 11 18 2))
  (.n 5 (.s 5 35) (.n 13 (.s 13 22) (.n 39 (.n 8 (.s 8 31) (.s 5 8) (.g 8 18 3)) (.s 5 39) (.g 3
  18 2)) (.g 13 13 3)) (.g 3 5 5))) (.s 9 35) (.g 18 35 2)))) (.n 41 (.n 1 (.s 1 40) (.n 45 (.n 63
  (.s 22 41) (.s 1 62) (.n 43 (.n 4 (.s 4 41) (.n 3 (.s 3 40) (.s 1 3) (.g 18 18 3)) (.g 9 18 4))
  (.s 1 43) (.g 2 43 2))) (.s 1 44) (.g 9 18 2)) (.g 1 1 1)) (.n 85 (.n 45 (.s 40 45) (.n 1 (.n 21
  (.s 1 21) (.s 21 41) (.n 86 (.s 1 85) (.s 41 45) (.n 3 (.n 6 (.s 3 3) (.n 34 (.s 3 31) (.n 38
  (.n 7 (.s 7 31) (.s 7 34) (.g 2 21 7)) (.s 6 38) (.g 2 18 2)) (.g 34 34 2)) (.g 11 21 6)) (.s 3
  41) (.g 2 3 9)))) (.s 1 44) (.g 1 1 1)) (.g 9 18 2)) (.s 41 44) (.g 2 2 9)) (.n 61 (.n 21 (.s 21
  40) (.n 92 (.s 31 61) (.n 30 (.s 30 31) (.s 30 62) (.n 71 (.s 31 40) (.s 21 71) (.n 23 (.n 1 (.s
  1 22) (.n 45 (.s 22 23) (.s 1 44) (.g 9 18 2)) (.g 1 1 1)) (.s 21 23) (.g 23 30 2)))) (.g 2 9
  9)) (.g 2 21 2)) (.n 1 (.n 21 (.s 1 21) (.n 23 (.s 1 22) (.s 21 23) (.n 82 (.n 42 (.s 40 42) (.s
  21 21) (.n 83 (.s 1 82) (.s 21 62) (.g 23 42 2))) (.s 21 61) (.g 23 41 2))) (.g 2 21 2)) (.s 1
  61) (.g 1 1 1)) (.g 2 41 2)))

def tree11_94_73 : Tree :=
  .n 38 (.n 28 (.n 6 (.s 6 22) (.n 12 (.s 12 28) (.s 6 6) (.n 50 (.s 22 28) (.s 6 44) (.n 16 (.s
  16 22) (.n 20 (.s 20 20) (.n 32 (.n 4 (.s 4 28) (.s 4 16) (.g 2 12 4)) (.s 16 16) (.g 2 12 2))
  (.g 12 20 2)) (.g 16 16 2)))) (.g 2 6 6)) (.n 16 (.s 16 22) (.s 16 28) (.n 8 (.n 14 (.s 8 14)
  (.s 14 14) (.n 30 (.s 8 22) (.n 46 (.s 8 38) (.n 48 (.s 8 40) (.n 60 (.s 22 38) (.s 30 30) (.n
  80 (.s 40 40) (.n 34 (.n 6 (.s 6 34) (.n 42 (.s 8 34) (.s 6 42) (.g 2 42 2)) (.g 2 6 6)) (.s 34
  46) (.g 2 14 2)) (.g 2 60 2))) (.g 14 16 2)) (.g 14 14 2)) (.g 14 30 2))) (.n 36 (.n 20 (.s 20
  20) (.s 8 20) (.n 58 (.s 22 36) (.n 50 (.n 4 (.s 4 36) (.s 4 4) (.n 72 (.s 22 50) (.s 28 44) (.g
  16 20 4))) (.s 8 50) (.g 16 16 2)) (.g 20 20 2))) (.s 8 28) (.g 2 16 2)) (.n 88 (.n 50 (.s 38
  50) (.n 6 (.n 94 (.s 6 88) (.s 44 50) (.g 11 11 8)) (.s 6 44) (.g 2 6 6)) (.g 16 16 2)) (.s 44
  44) (.g 8 62 2)))) (.n 16 (.s 16 22) (.n 8 (.n 48 (.s 8 40) (.n 60 (.s 22 38) (.s 16 44) (.n 14
  (.s 8 14) (.n 32 (.s 8 32) (.s 16 16) (.n 7 (.n 1 (.s 1 7) (.n 4 (.s 4 4) (.s 4 44) (.n 15 (.s 7
  8) (.s 1 14) (.g 11 15 4))) (.g 1 1 1)) (.s 7 7) (.g 7 7 2))) (.g 14 28 2))) (.g 2 28 2)) (.s 8
  8) (.g 2 8 2)) (.g 16 28 2))) (.n 6 (.n 82 (.n 42 (.s 40 42) (.n 76 (.s 6 76) (.s 38 38) (.n 88
  (.s 6 82) (.s 44 44) (.n 80 (.s 40 40) (.s 38 42) (.n 60 (.s 22 60) (.n 16 (.s 6 16) (.s 16 44)
  (.n 28 (.s 6 22) (.n 46 (.s 6 40) (.n 56 (.n 8 (.n 18 (.s 18 22) (.s 18 28) (.n 26 (.s 26 56)
  (.n 4 (.s 4 4) (.s 4 38) (.n 20 (.s 20 20) (.s 20 26) (.g 20 20 4))) (.g 18 26 2))) (.s 8 38)
  (.g 8 62 2)) (.s 28 28) (.g 2 56 2)) (.g 16 46 2)) (.g 16 28 2))) (.g 2 60 2))))) (.g 2 42 2))
  (.s 38 44) (.g 2 62 2)) (.s 6 38) (.g 2 6 6)) (.n 18 (.s 18 22) (.n 9 (.n 31 (.s 9 22) (.n 49
  (.s 9 40) (.s 18 31) (.n 20 (.s 20 20) (.n 10 (.n 1 (.s 1 9) (.n 5 (.s 5 5) (.n 4 (.n 6 (.s 4 6)
  (.s 1 5) (.g 6 38 2)) (.s 1 4) (.g 2 11 4)) (.g 2 2 5)) (.g 1 1 1)) (.s 10 10) (.g 10 10 2)) (.g
  11 20 2))) (.g 2 11 2)) (.s 9 9) (.g 9 11 2)) (.g 2 18 2))

def tree11_94_74 : Tree :=
  .n 66 (.n 33 (.s 33 33) (.n 88 (.s 22 66) (.s 33 55) (.n 8 (.s 4 4) (.n 52 (.s 4 48) (.s 8 44)
  (.n 32 (.n 18 (.s 4 18) (.n 64 (.s 32 32) (.n 31 (.n 1 (.s 1 31) (.n 17 (.s 17 31) (.s 1 17) (.g
  17 17 2)) (.g 1 1 1)) (.s 31 33) (.g 2 11 2)) (.g 2 64 2)) (.g 18 52 2)) (.s 8 32) (.g 2 32 2)))
  (.g 8 8 8))) (.g 33 33 2)) (.n 33 (.n 26 (.s 4 22) (.s 26 40) (.n 70 (.s 22 48) (.n 15 (.s 15
  33) (.s 15 40) (.n 35 (.n 31 (.s 4 31) (.n 13 (.s 13 22) (.s 13 31) (.n 57 (.s 22 35) (.n 24 (.s
  24 24) (.s 24 31) (.n 68 (.s 33 35) (.n 39 (.s 4 35) (.s 31 39) (.n 8 (.s 4 4) (.n 37 (.s 4 33)
  (.s 31 37) (.n 17 (.n 5 (.s 5 17) (.n 3 (.n 1 (.s 1 3) (.n 6 (.s 3 3) (.s 1 5) (.g 2 6 2)) (.g 1
  1 1)) (.s 3 5) (.g 3 3 2)) (.g 2 37 5)) (.s 17 40) (.g 2 17 2))) (.g 8 13 2))) (.g 24 26 2)))
  (.g 13 26 2))) (.g 2 11 2)) (.s 35 35) (.g 2 15 2))) (.g 26 26 2))) (.s 33 33) (.g 33 33 2)) (.n
  24 (.s 24 24) (.n 31 (.n 64 (.n 86 (.s 22 64) (.n 46 (.n 79 (.s 31 48) (.s 24 55) (.n 50 (.s 4
  46) (.n 6 (.n 16 (.s 6 16) (.s 16 24) (.n 5 (.n 36 (.s 5 31) (.s 36 50) (.g 2 16 2)) (.s 5 50)
  (.g 5 16 5))) (.s 6 44) (.g 6 6 6)) (.g 11 50 2))) (.s 40 46) (.g 2 46 2)) (.g 2 66 2)) (.s 24
  40) (.g 2 64 2)) (.s 24 31) (.g 2 11 2)) (.g 24 24 2))

def tree11_94_75 : Tree :=
  .n 84 (.n 80 (.s 4 80) (.s 40 40) (.n 88 (.s 4 84) (.s 44 44) (.n 8 (.s 4 4) (.n 5 (.n 1 (.s 1
  4) (.n 9 (.s 4 5) (.s 1 8) (.n 36 (.n 31 (.s 5 31) (.n 32 (.s 4 32) (.s 1 31) (.n 30 (.n 52 (.s
  22 30) (.s 8 44) (.g 2 32 2)) (.s 1 30) (.g 30 32 2))) (.g 2 11 2)) (.s 8 36) (.g 9 9 2))) (.g 1
  1 1)) (.n 35 (.n 13 (.s 13 22) (.s 5 8) (.n 49 (.s 35 49) (.s 5 44) (.g 13 49 2))) (.s 5 35) (.g
  35 35 2)) (.n 32 (.n 52 (.s 32 52) (.s 8 44) (.g 2 5 5)) (.s 8 32) (.g 11 32 5))) (.g 8 8 8))))
  (.s 40 44) (.n 55 (.n 33 (.s 22 33) (.n 77 (.s 22 55) (.s 33 44) (.n 7 (.n 48 (.s 7 48) (.n 8
  (.s 4 4) (.s 8 40) (.n 3 (.s 3 4) (.n 51 (.s 4 51) (.s 3 48) (.g 8 51 2)) (.g 2 3 8))) (.g 11 48
  2)) (.s 7 33) (.g 7 7 7))) (.g 33 33 2)) (.n 48 tree11_94_74 (.n 8 (.s 4 4) (.s 8 40) (.n 88 (.n
  92 (.s 4 88) (.s 44 48) (.n 18 (.s 4 18) (.n 66 (.s 22 66) (.s 18 48) (.g 8 66 2)) (.g 2 18 8)))
  (.s 40 48) (.g 8 8 8))) (.n 15 (.n 18 (.s 4 18) (.n 19 (.s 4 15) (.n 1 (.n 37 (.s 15 22) (.s 18
  19) (.n 5 (.s 1 4) (.n 21 (.s 1 21) (.s 19 21) (.n 45 (.n 60 (.s 15 45) (.s 5 55) (.g 21 21 2))
  (.s 5 40) (.g 21 45 2))) (.g 2 37 5))) (.s 1 18) (.g 1 1 1)) (.g 11 19 2)) (.g 18 48 2)) (.s 15
  40) (.g 15 15 2))) (.g 11 55 2))

def tree11_94_76 : Tree :=
  .n 9 (.n 31 (.s 9 22) (.n 13 (.s 9 13) (.s 13 31) (.n 62 (.n 53 (.s 9 53) (.n 71 (.s 9 62) (.s
  31 40) (.n 93 (.n 5 (.n 88 (.s 5 88) (.s 44 44) (.n 57 (.s 5 57) (.n 26 (.n 35 (.s 9 26) (.n 48
  (.s 22 26) (.n 7 (.n 6 (.n 33 (.s 7 26) (.n 68 (.s 6 62) (.s 33 35) (.g 2 68 2)) (.g 2 13 2))
  (.s 6 42) (.g 4 13 6)) (.s 7 35) (.g 4 4 7)) (.g 4 48 4)) (.g 4 13 2)) (.s 26 31) (.g 4 4 2))
  (.g 13 57 2))) (.n 26 (.n 35 (.s 9 26) (.s 5 35) (.g 4 13 2)) (.s 5 26) (.g 4 4 2)) (.g 13 13
  5)) (.s 40 53) (.g 4 71 2))) (.g 4 13 4)) (.s 31 31) (.g 13 13 4))) (.g 2 11 2)) (.n 31 (.n 51
  (.n 53 (.s 22 31) (.s 9 44) (.n 82 (.s 31 51) (.s 40 42) (.g 11 53 2))) (.s 9 42) (.g 4 11 4))
  (.s 9 31) (.g 2 11 2)) (.n 47 (.n 94 (.s 47 47) (.n 54 (.n 5 (.n 49 (.s 5 49) (.n 52 (.s 5 47)
  (.s 42 52) (.n 7 (.s 7 47) (.s 7 42) (.g 7 9 4))) (.g 2 11 4)) (.n 49 (.n 89 (.n 35 (.s 35 54)
  (.s 5 35) (.n 80 (.n 26 (.s 26 54) (.n 31 (.s 31 49) (.s 5 26) (.g 2 11 2)) (.g 4 4 2)) (.s 40
  40) (.g 9 35 4))) (.s 5 89) (.g 4 4 9)) (.s 5 44) (.g 2 11 4)) (.n 50 (.n 52 (.n 25 (.s 22 25)
  (.n 26 (.s 26 26) (.n 1 (.n 51 (.s 1 50) (.s 25 26) (.g 4 11 4)) (.s 1 25) (.g 1 1 1)) (.g 4 4
  2)) (.g 2 5 2)) (.s 42 52) (.g 5 11 4)) (.s 44 50) (.g 5 9 4))) (.s 40 54) (.g 9 9 4)) (.g 2 11
  9)) (.n 87 (.n 89 (.n 94 (.n 5 (.s 5 89) (.s 5 42) (.n 88 (.n 1 (.s 1 87) (.n 43 (.n 45 (.s 43
  45) (.s 1 44) (.g 4 5 4)) (.s 1 42) (.g 2 5 4)) (.g 1 1 1)) (.s 44 44) (.g 2 5 9))) (.s 47 47)
  (.g 2 11 9)) (.s 42 47) (.g 4 4 9)) (.s 40 47) (.g 2 4 9)) (.g 2 9 4))

def tree11_94_77 : Tree :=
  .n 32 (.n 64 (.s 32 32) (.n 16 (.s 16 16) (.s 8 8) (.n 10 (.s 10 22) (.n 18 (.s 4 18) (.s 8 10)
  (.n 54 (.s 22 32) (.s 10 54) (.g 18 18 2))) (.g 10 16 2))) (.g 2 44 2)) (.n 24 (.n 64 (.n 40 (.s
  24 40) (.s 8 32) (.n 20 (.s 4 20) (.n 12 (.s 12 12) (.s 8 12) (.n 10 (.n 42 (.s 22 42) (.n 74
  (.s 10 64) (.s 32 42) (.g 12 44 2)) (.g 12 12 2)) (.s 10 10) (.g 10 12 2))) (.g 2 20 2))) (.s 32
  32) (.g 2 44 2)) (.s 8 24) (.g 2 24 2)) (.n 1 (.n 3 (.s 1 3) (.n 5 (.s 1 4) (.s 3 5) (.n 21 (.s
  1 21) (.n 13 (.n 9 (.s 4 9) (.n 12 (.s 1 12) (.s 3 9) (.g 2 12 2)) (.g 5 9 2)) (.s 8 13) (.g 13
  13 2)) (.g 5 21 2))) (.g 2 3 3)) (.n 7 (.n 3 (.s 3 4) (.n 11 (.s 4 7) (.s 3 8) (.n 15 (.s 7 15)
  (.n 12 (.n 24 (.s 12 12) (.n 14 (.s 7 7) (.s 1 14) (.n 34 (.s 12 22) (.n 31 (.n 43 (.s 12 31)
  (.n 40 (.n 52 (.s 12 40) (.n 76 (.n 64 (.s 12 64) (.n 61 (.n 18 (.s 4 18) (.s 3 15) (.n 68 (.s 7
  61) (.s 34 34) (.g 18 32 2))) (.s 3 61) (.g 11 32 2)) (.g 2 44 2)) (.s 24 52) (.g 14 44 2)) (.g
  2 32 2)) (.s 3 40) (.g 11 11 2)) (.g 11 14 2)) (.s 3 31) (.g 2 11 2)) (.g 2 14 2))) (.g 2 24 2))
  (.s 3 12) (.g 2 12 2)) (.g 11 15 2))) (.g 2 3 3)) (.s 1 7) (.g 7 7 2)) (.n 11 (.s 11 11) (.n 3
  (.n 25 (.s 3 22) (.n 33 (.n 55 (.s 22 33) (.n 19 (.s 3 19) (.s 8 11) (.n 30 (.s 3 30) (.s 25 30)
  (.g 2 19 1))) (.g 2 44 1)) (.s 8 25) (.g 2 33 1)) (.g 1 25 2)) (.s 3 8) (.g 3 32 1)) (.g 1 1
  1)))

def tree11_94_78 : Tree :=
  .n 32 (.n 24 (.s 8 24) (.n 64 (.s 32 32) (.n 40 (.s 8 32) (.s 24 40) (.n 20 (.n 12 (.s 8 12) (.s
  12 12) (.n 10 (.s 10 10) (.n 14 (.s 8 14) (.s 4 10) (.g 12 14 2)) (.g 10 12 2))) (.s 4 20) (.g 2
  20 2))) (.g 2 44 2)) (.g 2 24 2)) (.n 64 (.n 16 (.s 8 8) (.s 16 16) (.n 36 (.n 28 (.s 8 28) (.s
  4 28) (.n 5 (.n 10 (.s 5 5) (.n 13 (.s 5 8) (.n 14 (.s 8 14) (.s 4 10) (.n 3 (.s 3 5) (.s 3 10)
  (.g 3 14 3))) (.g 13 13 2)) (.g 10 16 2)) (.n 10 (.n 74 (.s 10 64) (.n 42 (.s 22 42) (.s 32 42)
  (.n 12 (.s 10 12) (.n 24 (.n 62 (.n 48 (.s 24 24) (.n 70 (.s 8 62) (.s 4 70) (.n 26 (.s 10 26)
  (.s 26 48) (.g 26 26 2))) (.g 2 28 2)) (.s 12 62) (.g 2 42 2)) (.s 12 12) (.g 2 24 2)) (.g 12 12
  2))) (.g 28 28 2)) (.s 5 5) (.g 10 16 2)) (.g 5 5 2))) (.s 4 32) (.g 2 16 2))) (.s 32 32) (.g 2
  44 2)) (.n 6 (.n 3 (.s 3 3) (.n 7 (.n 13 (.s 6 7) (.n 16 (.s 6 16) (.s 3 13) (.n 1 (.s 1 6) (.s
  1 3) (.n 26 (.n 20 (.s 6 20) (.n 33 (.s 7 26) (.s 13 20) (.g 2 33 1)) (.g 1 1 2)) (.s 13 13) (.g
  1 16 1)))) (.g 13 13 2)) (.s 3 4) (.g 7 7 2)) (.g 2 3 3)) (.n 12 (.n 24 (.s 12 12) (.n 10 (.s 10
  12) (.s 4 6) (.n 30 (.s 8 22) (.s 6 24) (.g 2 10 2))) (.g 2 24 2)) (.s 6 6) (.g 2 12 2)) (.n 30
  (.s 8 22) (.n 26 (.n 52 (.s 26 26) (.n 56 (.n 82 (.s 26 56) (.s 30 52) (.g 32 32 2)) (.s 4 52)
  (.g 6 32 2)) (.g 2 32 2)) (.s 4 26) (.g 2 6 2)) (.g 6 6 2)))

def tree11_94_79 : Tree :=
  .n 9 (.n 13 (.s 9 13) (.n 18 (.s 9 9) (.n 31 (.s 9 22) (.s 13 18) (.n 5 (.n 11 (.s 11 11) (.n 24
  (.n 14 (.s 5 9) (.s 4 14) (.n 12 (.s 12 12) (.n 46 (.s 22 24) (.n 1 (.n 64 (.n 40 (.s 24 40) (.n
  63 (.s 1 63) (.n 51 (.n 17 (.s 5 17) (.s 4 13) (.n 52 (.s 1 51) (.s 11 52) (.g 17 17 2))) (.s 11
  40) (.g 2 31 2)) (.g 14 31 2)) (.g 8 14 2)) (.s 18 46) (.g 2 44 2)) (.s 1 11) (.g 8 14 1)) (.g
  14 14 2)) (.g 12 14 2))) (.s 11 13) (.g 2 24 2)) (.g 2 11 2)) (.s 5 13) (.g 5 8 2))) (.g 8 18
  2)) (.g 13 13 2)) (.n 13 (.n 18 (.n 5 (.s 5 13) (.s 4 5) (.n 31 (.s 13 18) (.n 35 (.s 13 22) (.s
  4 31) (.n 40 (.s 18 22) (.s 9 31) (.n 11 (.s 11 11) (.n 15 (.n 3 (.s 3 15) (.n 28 (.s 13 15) (.s
  3 28) (.g 2 8 2)) (.g 3 5 3)) (.s 4 11) (.g 2 15 2)) (.g 11 11 2)))) (.g 5 8 2))) (.s 9 9) (.g 8
  18 2)) (.s 4 9) (.g 13 13 2)) (.n 35 (.n 13 (.s 13 22) (.n 70 (.s 35 35) (.n 17 (.n 83 (.n 18
  (.s 17 18) (.n 34 (.s 17 17) (.n 36 (.n 57 (.s 22 35) (.s 13 57) (.n 30 (.n 31 (.n 66 (.s 17 66)
  (.s 4 66) (.n 6 (.s 6 30) (.n 3 (.n 28 (.s 3 28) (.s 6 28) (.g 2 8 2)) (.s 3 3) (.g 8 9 3)) (.g
  6 6 6))) (.s 13 18) (.g 8 31 2)) (.s 4 30) (.g 9 30 2))) (.s 18 18) (.g 9 9 2)) (.g 8 8 2)) (.g
  8 18 2)) (.s 13 70) (.g 2 9 8)) (.s 4 13) (.g 9 17 2)) (.g 8 44 2)) (.g 13 13 2)) (.n 70 (.n 92
  (.s 22 70) (.n 88 (.n 18 (.s 18 70) (.n 17 (.n 36 (.n 71 (.s 17 71) (.n 39 (.s 17 22) (.s 4 35)
  (.n 19 (.s 17 19) (.n 90 (.n 53 (.s 17 36) (.s 18 35) (.n 73 (.s 17 73) (.s 19 73) (.g 2 53 2)))
  (.s 19 71) (.g 9 9 8)) (.g 2 19 2))) (.g 9 44 2)) (.s 18 18) (.g 9 9 2)) (.s 17 18) (.g 9 17 2))
  (.g 8 18 2)) (.s 4 88) (.g 8 8 8)) (.g 2 9 9)) (.s 35 35) (.g 8 44 2)) (.g 8 9 2))

def tree11_94_80 : Tree :=
  .n 44 (.s 22 22) (.n 11 (.s 11 11) tree11_94_71 (.n 40 (.n 62 (.s 22 40) (.n 31 (.n 18 (.s 18
  22) (.s 18 44) tree11_94_72) (.s 31 31) (.g 2 11 2)) tree11_94_73) (.n 4 tree11_94_75 (.s 4 40)
  (.n 42 (.n 20 (.s 20 22) (.s 20 20) (.n 84 (.s 42 42) (.s 40 44) (.n 64 (.s 22 42) (.n 24 (.n 46
  (.s 22 24) (.n 18 (.s 18 24) (.s 18 46) (.n 48 (.s 24 24) (.n 8 (.n 30 (.s 8 22) (.n 16 (.s 8 8)
  (.s 16 30) (.n 32 (.s 8 24) (.s 32 32) (.g 16 32 4))) (.g 18 30 4)) (.s 8 40) (.g 4 8 8)) (.g 18
  48 2))) (.g 20 46 2)) (.s 24 40) (.g 2 4 2)) (.g 2 64 2)))) tree11_94_76 (.g 2 4 4))) (.g 11 11
  2))) (.n 4 (.n 8 (.s 4 4) tree11_94_77 (.n 18 (.s 4 18) (.n 6 (.n 28 (.s 6 22) (.n 10 (.s 4 6)
  (.s 10 18) (.n 36 (.n 16 (.s 6 16) (.n 72 (.s 36 36) (.n 34 (.n 88 (.n 90 (.n 70 (.s 34 36) (.n
  82 (.s 6 82) (.n 94 (.s 4 90) (.n 64 (.n 24 (.s 24 64) (.s 24 70) (.g 2 24 2)) (.s 18 64) (.g 2
  44 2)) (.g 2 2 10)) (.g 2 8 8)) (.g 8 44 2)) (.s 18 72) (.g 8 10 8)) (.s 16 72) (.g 8 8 8)) (.s
  16 18) (.g 8 8 2)) (.g 10 44 2)) (.g 10 16 2)) (.s 18 18) (.g 8 10 2))) (.g 2 8 2)) (.n 24 (.n
  28 (.s 4 24) (.n 34 (.n 12 (.s 12 12) (.s 6 6) (.n 38 (.s 4 34) (.n 32 (.n 64 (.s 32 32) (.n 70
  (.n 92 (.s 22 70) (.s 28 64) (.g 8 12 8)) (.s 6 64) (.g 8 44 2)) (.g 2 44 2)) (.s 6 32) (.g 2 12
  2)) (.g 8 12 2))) (.s 6 28) (.g 8 8 2)) (.g 2 8 2)) (.s 6 18) (.g 2 24 2)) (.n 26 (.s 4 22) (.n
  13 (.n 9 (.s 4 9) (.s 9 9) (.n 17 (.s 4 13) (.n 35 (.s 13 22) (.s 17 18) (.g 8 9 2)) (.g 9 17
  2))) (.s 13 13) (.g 13 13 2)) (.g 2 6 2))) (.g 8 18 2))) (.n 8 tree11_94_78 (.s 4 4)
  tree11_94_79) (.g 4 4 4))

def tree11_94_81 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 1 (.s 1 10) (.s 1 5) (.n 12 (.n 20 (.s 10 10) (.n 21 (.s 10 11) (.n 13
  (.n 54 (.s 10 44) (.s 21 33) (.n 3 (.s 3 10) (.s 3 3) (.n 25 (.s 12 13) (.s 5 20) (.g 2 25 3))))
  (.s 13 20) (.g 2 2 1)) (.g 1 2 2)) (.g 1 1 2)) (.s 6 6) (.g 1 2 1))) (.g 5 5 5)) (.n 5 (.n 16
  (.s 5 11) (.s 6 10) (.n 39 (.s 5 39) (.s 6 33) (.n 1 (.n 4 (.s 1 4) (.s 4 6) (.n 3 (.n 12 (.s 1
  11) (.s 6 6) (.n 32 (.n 21 (.s 11 21) (.n 35 (.s 3 32) (.n 15 (.n 25 (.n 17 (.s 15 17) (.n 7 (.s
  7 25) (.s 7 10) (.g 7 12 4)) (.g 4 17 2)) (.s 10 25) (.g 12 25 2)) (.s 6 15) (.g 4 15 4)) (.g 2
  35 2)) (.g 16 21 2)) (.s 10 22) (.g 2 12 2))) (.s 3 3) (.g 3 16 4))) (.n 21 (.n 23 (.s 21 23)
  (.s 1 22) (.n 3 (.n 43 (.n 14 (.s 3 11) (.n 36 (.n 57 (.s 21 36) (.n 35 (.n 32 (.s 3 32) (.s 1
  32) (.n 7 (.s 7 36) (.s 1 6) (.g 7 7 2))) (.s 22 35) (.g 2 35 2)) (.g 16 23 2)) (.s 14 22) (.g 2
  16 2)) (.g 14 23 2)) (.s 10 33) (.g 2 23 2)) (.s 3 3) (.g 2 3 2))) (.s 1 21) (.g 16 21 2)) (.n
  12 (.n 23 (.s 11 12) (.s 10 23) (.g 23 23 1)) (.s 6 6) (.g 1 2 1))))) (.s 5 5) (.g 5 5 5)) (.n
  27 (.n 38 (.s 11 27) (.n 5 (.n 16 (.s 5 11) (.s 6 16) (.n 71 (.s 27 44) (.s 33 38) (.n 32 (.s 5
  27) (.s 6 32) (.n 3 (.n 12 (.n 30 (.s 3 27) (.n 7 (.s 5 7) (.n 36 (.n 39 (.s 3 36) (.s 6 33) (.n
  14 (.s 3 11) (.s 7 7) (.g 14 39 2))) (.s 6 30) (.g 2 16 2)) (.g 7 7 2)) (.g 2 10 2)) (.s 6 6)
  (.g 2 12 2)) (.s 3 3) (.g 2 3 3))))) (.s 5 33) (.g 5 5 5)) (.g 10 10 2)) (.s 6 27) (.g 10 27 2))

def tree11_94_82 : Tree :=
  .n 4 (.n 62 (.s 4 62) (.n 31 (.n 35 (.s 4 31) (.n 40 (.s 4 40) (.s 22 40) (.n 20 (.s 11 20) (.n
  27 (.s 4 27) (.s 27 35) (.n 10 (.n 7 (.s 4 7) (.n 5 (.s 5 5) (.n 26 (.n 30 (.s 4 26) (.s 5 30)
  (.g 6 6 2)) (.s 7 26) (.g 2 6 2)) (.g 5 5 5)) (.g 2 7 2)) (.s 10 10) (.g 10 27 2))) (.g 2 20
  2))) (.g 2 35 2)) (.s 31 31) (.g 6 31 2)) (.g 2 6 6)) (.n 26 (.n 37 (.s 11 26) (.s 4 33) (.n 13
  (.s 13 13) (.n 92 (.s 26 66) (.n 35 (.n 79 (.s 35 44) (.s 13 79) (.g 6 55 2)) (.s 13 22) (.g 2
  35 2)) (.g 37 37 2)) (.g 6 13 2))) (.s 4 22) (.g 2 6 2)) (.n 13 (.n 24 (.s 11 13) (.n 26 (.s 13
  13) (.n 31 (.s 13 31) (.n 46 (.n 48 (.n 5 (.n 62 (.n 64 (.n 35 (.s 11 35) (.n 75 (.s 11 64) (.n
  42 (.n 40 (.n 53 (.s 5 48) (.s 22 31) (.n 29 (.s 11 29) (.n 58 (.n 60 (.n 30 (.s 30 30) (.n 15
  (.n 28 (.s 13 15) (.n 57 (.s 5 57) (.s 22 35) (.n 1 (.n 37 (.s 5 37) (.n 59 (.s 1 58) (.s 22 37)
  (.n 3 (.n 21 (.s 21 21) (.n 39 (.s 1 39) (.n 51 (.s 3 48) (.s 21 30) (.n 71 (.s 5 66) (.n 61 (.s
  1 60) (.s 22 39) (.n 41 (.s 1 40) (.s 30 41) (.g 2 41 2))) (.g 2 51 2))) (.g 2 39 2)) (.g 2 21
  4)) (.s 3 26) (.g 2 3 6))) (.g 2 37 2)) (.s 1 28) (.g 1 2 6))) (.g 4 6 2)) (.s 15 15) (.g 2 15
  4)) (.g 6 6 2)) (.s 29 31) (.g 2 4 6)) (.s 29 29) (.g 2 2 6)) (.g 6 29 2))) (.s 35 40) (.g 2 2
  4)) (.s 33 42) (.g 2 4 4)) (.g 2 55 2)) (.g 2 35 2)) (.s 31 33) (.g 4 6 6)) (.s 31 31) (.g 2 6
  6)) (.s 5 26) (.g 4 6 5)) (.s 22 26) (.g 6 6 4)) (.s 22 24) (.g 4 6 4)) (.g 6 31 2)) (.g 2 6 2))
  (.g 2 4 2)) (.n 35 (.n 46 (.s 11 35) (.s 13 33) (.g 4 6 4)) (.s 13 22) (.g 2 35 2)) (.g 6 13 4))

def tree11_94_83 : Tree :=
  .n 21 (.n 32 (.s 11 21) (.n 42 (.s 21 21) (.n 65 (.s 21 44) (.n 84 (.n 63 (.s 21 63) (.n 10 (.s
  10 11) (.s 10 22) (.n 40 (.s 40 44) (.n 23 (.s 21 23) (.s 23 40) (.n 43 (.n 64 (.s 21 43) (.s 22
  42) (.g 23 23 2)) (.s 22 43) (.g 2 23 2))) (.g 10 12 2))) (.g 12 33 2)) (.s 42 42) (.g 33 33 2))
  (.g 14 33 2)) (.g 12 12 2)) (.g 2 12 2)) (.n 1 (.n 42 (.n 53 (.s 11 42) (.n 84 (.s 42 42) (.n 32
  (.n 43 (.s 1 42) (.s 21 22) (.n 75 (.n 31 (.s 1 31) (.s 22 31) (.n 74 (.s 1 74) (.s 21 53) (.n 6
  (.s 3 3) (.n 28 (.n 25 (.s 3 25) (.n 46 (.n 23 (.s 23 23) (.n 61 (.n 62 (.s 1 61) (.s 22 62) (.n
  4 (.s 1 3) (.s 4 21) (.g 12 14 4))) (.s 23 61) (.g 12 31 2)) (.g 2 23 2)) (.s 21 25) (.g 14 14
  2)) (.g 25 31 2)) (.s 6 22) (.g 28 28 2)) (.g 6 14 6)))) (.s 22 53) (.g 14 43 2))) (.s 21 32)
  (.g 2 12 2)) (.g 33 33 2)) (.g 2 33 2)) (.s 21 21) (.g 12 12 2)) (.s 1 21) (.g 1 2 1)) (.n 41
  (.s 3 41) (.n 63 (.n 60 (.s 3 60) (.n 19 (.s 19 44) (.s 19 22) (.n 4 (.n 1 (.s 1 3) (.n 42 (.n
  39 (.s 3 39) (.n 46 (.s 4 42) (.n 40 (.s 4 40) (.s 1 39) (.n 8 (.s 3 8) (.n 49 (.n 59 (.s 4 59)
  (.s 1 59) (.n 5 (.s 5 44) (.s 5 41) (.g 2 12 5))) (.s 8 41) (.g 12 19 2)) (.g 8 14 2))) (.g 14
  14 2)) (.g 2 19 2)) (.s 1 41) (.g 12 12 2)) (.g 1 2 1)) (.n 56 (.n 53 (.s 3 53) (.n 49 (.n 46
  (.s 3 46) (.n 42 (.n 39 (.s 3 39) (.n 8 (.s 3 8) (.s 4 4) (.n 7 (.s 7 42) (.s 7 39) (.g 7 8 2)))
  (.g 2 19 2)) (.s 4 42) (.g 12 12 2)) (.g 14 14 2)) (.s 4 49) (.g 12 19 2)) (.g 2 33 2)) (.s 4
  56) (.g 19 19 2)) (.n 52 (.s 11 52) (.n 74 (.s 11 63) (.s 22 52) (.g 19 19 4)) (.g 2 14 4))))
  (.g 21 21 2)) (.s 22 41) (.g 12 33 2)) (.g 2 21 2))

def tree11_94_84 : Tree :=
  .n 14 (.s 3 11) (.n 8 (.s 3 8) (.s 8 14) (.n 7 (.n 28 (.n 88 (.s 44 44) (.n 4 (.s 3 4) (.n 84
  (.n 10 (.s 3 7) (.s 4 10) (.n 92 (.n 18 (.s 7 11) (.s 4 14) (.n 46 (.s 46 46) (.n 42 (.s 42 42)
  (.s 4 42) (.n 6 (.s 3 3) (.n 16 (.s 16 28) (.s 6 16) (.g 8 16 2)) (.g 6 18 2))) (.g 10 18 2)))
  (.s 4 88) (.g 10 10 8))) (.s 4 84) (.g 33 33 2)) (.n 55 (.s 11 44) (.n 77 (.n 41 (.s 3 41) (.s
  14 41) (.n 21 (.s 7 21) (.n 1 (.n 76 (.s 1 76) (.s 21 55) (.g 2 2 8)) (.s 1 21) (.g 1 4 4)) (.g
  2 21 2))) (.s 22 55) (.g 8 33 4)) (.g 4 33 2))) (.g 8 8 8)) (.s 14 14) (.g 2 8 2)) (.s 7 7) (.g
  7 8 2))) (.n 12 (.n 1 (.s 1 11) (.n 23 (.s 11 12) (.s 1 22) (.n 55 (.s 11 44) (.n 56 (.s 12 44)
  (.s 1 55) (.n 15 (.s 3 12) (.n 24 (.s 12 12) (.n 46 (.n 34 (.s 12 34) (.n 43 (.s 3 43) (.n 19
  (.n 65 (.s 19 46) (.s 22 43) (.g 14 33 2)) (.s 15 19) (.g 19 19 2)) (.g 2 23 2)) (.g 2 14 2))
  (.s 22 24) (.g 14 14 2)) (.g 14 24 2)) (.g 15 23 2))) (.g 14 23 2))) (.g 1 14 2)) (.n 34 (.n 6
  (.s 3 3) (.s 6 6) (.n 10 (.s 10 34) (.s 10 12) (.n 78 (.s 34 44) (.n 66 (.n 1 (.n 65 (.s 1 65)
  (.n 13 (.n 53 (.s 13 53) (.s 12 53) (.g 2 33 2)) (.s 13 65) (.g 2 13 2)) (.g 14 33 2)) (.n 13
  (.n 53 (.s 13 53) (.n 57 (.s 13 44) (.n 65 (.n 58 (.n 62 (.s 3 62) (.n 61 (.s 3 58) (.s 1 61)
  (.g 10 33 2)) (.g 2 6 6)) (.s 1 57) (.g 2 2 6)) (.s 12 53) (.g 14 33 2)) (.g 6 33 2)) (.g 2 33
  2)) (.s 1 12) (.g 2 13 2)) (.g 10 14 1)) (.s 12 66) (.g 2 10 6)) (.g 10 14 6)))) (.s 12 22) (.g
  2 14 2)) tree11_94_83)

def tree11_94_85 : Tree :=
  .n 88 (.s 44 44) (.n 6 (.n 17 (.s 6 11) (.s 5 17) (.n 8 (.n 52 (.s 8 44) (.n 36 (.s 8 36) (.s 36
  52) (.n 55 (.s 11 44) (.s 3 52) (.n 4 (.s 4 4) (.n 1 (.n 9 (.s 1 8) (.s 4 5) (.g 9 9 2)) (.s 1
  3) (.g 1 17 2)) (.g 4 33 2)))) (.g 17 17 2)) (.s 3 5) (.n 91 (.n 85 (.s 6 85) (.s 3 85) (.n 50
  (.s 6 44) (.n 53 (.n 9 (.s 9 44) (.n 59 (.s 6 53) (.s 9 50) (.g 8 33 2)) (.g 2 2 9)) (.s 3 50)
  (.g 2 33 2)) (.g 17 50 2))) (.s 3 88) (.g 2 17 8)))) (.s 3 3) (.n 66 (.n 93 (.n 27 (.s 27 66)
  (.s 5 22) (.n 83 (.n 72 (.s 11 72) (.n 10 (.s 10 83) (.s 5 5) (.n 94 (.s 11 83) (.s 22 72) (.g 2
  2 10))) (.g 27 27 2)) (.s 5 83) (.g 2 27 6))) (.s 5 88) (.g 6 33 6)) (.s 22 66) (.g 6 6 6))) (.n
  8 (.n 19 (.s 8 11) (.s 3 19) (.n 4 (.s 4 4) (.n 1 (.n 7 (.s 1 7) (.s 3 4) (.n 18 (.n 27 (.n 35
  (.s 8 27) (.n 70 (.n 9 (.s 1 8) (.s 4 5) (.n 16 (.s 8 8) (.n 29 (.s 11 18) (.n 81 (.s 11 70) (.n
  51 (.n 34 (.n 85 (.s 34 51) (.s 4 81) (.g 2 2 9)) (.s 5 29) (.g 7 9 2)) (.s 16 35) (.g 19 51 2))
  (.g 9 9 7)) (.g 2 9 2)) (.g 9 16 7))) (.s 35 35) (.g 19 33 2)) (.g 35 35 2)) (.s 5 22) (.g 2 7
  2)) (.s 4 18) (.g 7 18 7))) (.s 1 3) (.n 6 (.n 52 (.s 8 44) (.n 14 (.s 6 8) (.n 38 (.s 6 38) (.s
  14 38) (.g 1 19 2)) (.g 1 14 2)) (.g 1 33 2)) (.s 3 3) (.g 1 33 6))) (.g 19 33 4))) (.s 3 5) (.g
  8 8 8))

def tree11_94_86 : Tree :=
  .n 33 (.s 11 33) (.n 55 (.s 11 44) (.s 22 33) (.n 6 (.n 5 (.s 5 6) (.n 17 (.s 6 11) (.s 5 17)
  (.n 38 (.s 6 38) (.s 5 33) (.n 10 (.n 3 (.s 3 3) (.n 4 (.s 4 6) (.n 18 (.n 1 (.s 1 10) (.s 1 3)
  (.n 7 (.s 7 11) (.s 3 4) (.g 1 7 1))) (.s 4 18) (.g 2 18 2)) (.g 2 17 4)) (.g 3 17 2)) (.s 5 5)
  (.g 10 10 2)))) (.g 5 5 5)) tree11_94_81 (.n 66 tree11_94_82 (.s 33 33) (.g 6 6 6)))) (.n 3
  tree11_94_84 (.n 5 (.n 6 (.s 5 6) (.s 3 3) (.n 4 (.n 9 (.s 4 5) (.n 13 (.n 57 (.s 13 44) (.n 66
  (.n 53 (.s 13 53) (.n 62 (.s 4 62) (.s 9 53) (.g 2 6 6)) (.g 2 33 2)) (.s 9 57) (.g 6 6 6)) (.g
  6 33 2)) (.s 9 13) (.g 2 13 2)) (.g 6 9 2)) (.n 26 (.n 13 (.s 13 13) (.n 9 (.n 53 (.s 9 44) (.n
  57 (.n 66 (.s 9 57) (.s 13 53) (.g 6 6 6)) (.s 4 53) (.g 6 33 2)) (.g 2 33 2)) (.s 4 9) (.g 6 9
  2)) (.g 2 13 2)) (.s 4 22) (.g 2 6 2)) (.n 55 (.s 11 44) (.n 58 (.n 53 (.s 5 53) (.n 75 (.n 64
  (.s 11 64) (.n 9 (.n 66 (.s 9 66) (.n 84 (.s 9 75) (.n 13 (.n 62 (.s 13 62) (.s 22 62) (.g 2 6
  6)) (.s 13 53) (.g 2 13 2)) (.g 33 33 2)) (.g 6 6 6)) (.s 9 55) (.g 6 9 2)) (.g 4 6 6)) (.s 22
  53) (.g 6 33 4)) (.g 2 33 2)) (.s 3 55) (.g 2 2 6)) (.g 4 33 2)))) tree11_94_85 (.n 25 (.n 55
  (.s 11 44) (.n 52 (.n 19 (.s 19 25) (.s 3 19) (.n 69 (.s 25 44) (.n 66 (.n 77 (.s 11 66) (.s 22
  55) (.n 26 (.s 26 26) (.n 27 (.s 25 27) (.n 13 (.n 53 (.s 13 53) (.s 26 27) (.g 2 33 2)) (.s 13
  13) (.g 2 13 2)) (.g 5 27 5)) (.g 26 33 2))) (.s 3 66) (.g 2 19 5)) (.g 5 19 5))) (.s 3 52) (.g
  2 5 5)) (.g 5 5 5)) (.s 3 22) (.g 2 5 2))) (.g 3 3 3))

def tree11_94_87 : Tree :=
  .n 66 (.n 33 (.s 33 33) (.n 26 (.s 26 40) (.s 4 22) (.n 70 (.n 15 (.s 15 40) (.s 15 33) (.n 35
  (.s 35 35) (.n 31 (.n 13 (.s 13 31) (.s 13 22) (.n 57 (.n 24 (.s 24 31) (.s 24 24) (.n 68 (.n 39
  (.s 31 39) (.s 4 35) (.n 8 (.n 37 (.s 31 37) (.s 4 33) (.n 17 (.s 17 40) (.n 5 (.n 3 (.s 3 5)
  (.n 1 (.n 6 (.s 1 5) (.s 3 3) (.g 2 6 2)) (.s 1 3) (.g 1 1 1)) (.g 3 3 2)) (.s 5 17) (.g 2 37
  5)) (.g 2 17 2))) (.s 4 4) (.g 8 13 2))) (.s 33 35) (.g 24 26 2))) (.s 22 35) (.g 13 26 2))) (.s
  4 31) (.g 2 11 2)) (.g 2 15 2))) (.s 22 48) (.g 26 26 2))) (.g 33 33 2)) (.n 33 (.n 88 (.s 33
  55) (.s 22 66) (.n 8 (.n 52 (.s 8 44) (.s 4 48) (.n 18 (.n 32 (.s 8 32) (.n 64 (.n 31 (.s 31 33)
  (.n 1 (.n 17 (.s 1 17) (.s 17 31) (.g 17 17 2)) (.s 1 31) (.g 1 1 1)) (.g 2 11 2)) (.s 32 32)
  (.g 2 64 2)) (.g 2 32 2)) (.s 4 18) (.g 18 52 2))) (.s 4 4) (.g 8 8 8))) (.s 33 33) (.g 33 33
  2)) (.n 24 (.n 31 (.s 24 31) (.n 64 (.s 24 40) (.n 33 (.n 86 (.n 46 (.s 40 46) (.n 79 (.s 24 55)
  (.s 31 48) (.n 50 (.n 6 (.s 6 44) (.n 37 (.n 16 (.s 16 24) (.s 6 16) (.n 32 (.n 5 (.s 5 32) (.n
  1 (.s 1 32) (.s 1 4) (.g 1 1 1)) (.g 5 16 5)) (.s 32 32) (.g 16 32 2))) (.s 6 31) (.g 11 37 2))
  (.g 6 6 6)) (.s 4 46) (.g 11 50 2))) (.g 2 46 2)) (.s 22 64) (.g 2 66 2)) (.s 31 33) (.g 33 33
  2)) (.g 2 64 2)) (.g 2 11 2)) (.s 24 24) (.g 24 24 2))

def tree11_94_88 : Tree :=
  .n 84 (.s 40 44) (.n 80 (.s 40 40) (.s 4 80) (.n 88 (.s 44 44) (.s 4 84) (.n 8 (.n 5 (.n 35 (.s
  5 35) (.n 13 (.s 5 8) (.s 13 22) (.n 49 (.s 5 44) (.s 35 49) (.g 13 49 2))) (.g 35 35 2)) (.n 1
  (.n 9 (.s 1 8) (.s 4 5) (.n 36 (.s 8 36) (.n 31 (.n 32 (.s 1 31) (.s 4 32) (.n 30 (.s 1 30) (.n
  52 (.s 8 44) (.s 22 30) (.g 2 32 2)) (.g 30 32 2))) (.s 5 31) (.g 2 11 2)) (.g 9 9 2))) (.s 1 4)
  (.g 1 1 1)) (.n 32 (.s 8 32) (.n 52 (.s 8 44) (.s 32 52) (.g 2 5 5)) (.g 11 32 5))) (.s 4 4) (.g
  8 8 8)))) (.n 55 (.n 48 (.n 8 (.s 8 40) (.s 4 4) (.n 88 (.s 40 48) (.n 92 (.s 44 48) (.s 4 88)
  (.n 18 (.n 66 (.s 18 48) (.s 22 66) (.g 8 66 2)) (.s 4 18) (.g 2 18 8))) (.g 8 8 8)))
  tree11_94_87 (.n 18 (.n 15 (.s 15 40) (.n 19 (.n 1 (.s 1 18) (.n 37 (.s 18 19) (.s 15 22) (.n 5
  (.n 21 (.s 19 21) (.s 1 21) (.n 45 (.s 5 40) (.n 60 (.s 5 55) (.s 15 45) (.g 21 21 2)) (.g 21 45
  2))) (.s 1 4) (.g 2 37 5))) (.g 1 1 1)) (.s 4 15) (.g 11 19 2)) (.g 15 15 2)) (.s 4 18) (.g 18
  48 2))) (.n 33 (.n 77 (.s 33 44) (.s 22 55) (.n 7 (.s 7 33) (.n 48 (.n 8 (.s 8 40) (.s 4 4) (.n
  3 (.n 51 (.s 3 48) (.s 4 51) (.g 8 51 2)) (.s 3 4) (.g 2 3 8))) (.s 7 48) (.g 11 48 2)) (.g 7 7
  7))) (.s 22 33) (.g 33 33 2)) (.g 11 55 2))

def tree11_94_89 : Tree :=
  .n 9 (.n 31 (.s 9 31) (.n 51 (.s 9 42) (.n 53 (.s 9 44) (.s 22 31) (.n 82 (.s 40 42) (.s 31 51)
  (.g 11 53 2))) (.g 4 11 4)) (.g 2 11 2)) (.n 31 (.n 13 (.s 13 31) (.s 9 13) (.n 62 (.s 31 31)
  (.n 53 (.n 71 (.s 31 40) (.s 9 62) (.n 93 (.s 40 53) (.n 5 (.n 26 (.s 5 26) (.n 35 (.s 5 35) (.s
  9 26) (.g 4 13 2)) (.g 4 4 2)) (.n 88 (.s 44 44) (.s 5 88) (.n 57 (.n 26 (.s 26 31) (.n 35 (.n
  48 (.n 7 (.s 7 35) (.n 6 (.s 6 42) (.n 33 (.n 68 (.s 33 35) (.s 6 62) (.g 2 68 2)) (.s 7 26) (.g
  2 13 2)) (.g 4 13 6)) (.g 4 4 7)) (.s 22 26) (.g 4 48 4)) (.s 9 26) (.g 4 13 2)) (.g 4 4 2)) (.s
  5 57) (.g 13 57 2))) (.g 13 13 5)) (.g 4 71 2))) (.s 9 53) (.g 4 13 4)) (.g 13 13 4))) (.s 9 22)
  (.g 2 11 2)) (.n 47 (.n 87 (.s 40 47) (.n 89 (.s 42 47) (.n 94 (.s 47 47) (.n 5 (.s 5 42) (.s 5
  89) (.n 65 (.n 67 (.n 88 (.s 44 44) (.n 25 (.s 25 40) (.n 27 (.s 27 40) (.n 1 (.n 50 (.n 49 (.s
  1 49) (.s 22 27) (.g 2 11 4)) (.s 25 25) (.g 5 9 4)) (.s 1 87) (.g 1 1 1)) (.g 4 5 2)) (.g 2 5
  2)) (.g 2 5 9)) (.s 22 67) (.g 11 11 5)) (.s 22 65) (.g 9 11 5))) (.g 2 11 9)) (.g 4 4 9)) (.g 2
  4 9)) (.n 94 (.n 54 (.s 40 54) (.n 5 (.n 49 (.s 5 44) (.n 89 (.s 5 89) (.n 35 (.s 5 35) (.s 35
  54) (.n 80 (.s 40 40) (.n 26 (.n 31 (.s 5 26) (.s 31 49) (.g 2 11 2)) (.s 26 54) (.g 4 4 2)) (.g
  9 35 4))) (.g 4 4 9)) (.g 2 11 4)) (.n 49 (.n 52 (.s 42 52) (.s 5 47) (.n 7 (.s 7 42) (.s 7 47)
  (.g 7 9 4))) (.s 5 49) (.g 2 11 4)) (.n 25 (.n 65 (.s 25 40) (.n 43 (.n 87 (.s 43 44) (.s 22 65)
  (.g 2 4 9)) (.s 22 43) (.g 2 5 4)) (.g 9 11 5)) (.s 22 25) (.g 2 5 2))) (.g 9 9 4)) (.s 47 47)
  (.g 2 11 9)) (.g 2 9 4))

def tree11_94_90 : Tree :=
  .n 9 (.n 53 (.s 9 44) (.s 22 31) (.n 71 (.s 9 62) (.s 31 40) (.n 35 (.s 9 35) (.n 3 (.n 47 (.s 3
  44) (.n 82 (.n 38 (.s 38 44) (.n 73 (.s 9 73) (.s 35 38) (.g 2 53 2)) (.g 2 18 2)) (.s 35 47)
  (.g 11 53 2)) (.g 11 18 2)) (.n 6 (.n 38 (.s 6 38) (.s 3 35) (.g 2 18 2)) (.s 3 3) (.g 6 11 6))
  (.n 5 (.n 13 (.n 39 (.s 5 39) (.n 8 (.s 5 8) (.s 8 31) (.g 8 18 3)) (.g 3 18 2)) (.s 13 22) (.g
  13 13 3)) (.s 5 35) (.g 3 5 5))) (.g 18 35 2)))) (.s 9 22) (.n 41 (.n 85 (.s 41 44) (.n 45 (.n 1
  (.s 1 44) (.n 21 (.s 21 41) (.s 1 21) (.n 86 (.s 41 45) (.s 1 85) (.n 3 (.s 3 41) (.n 6 (.n 34
  (.n 38 (.s 6 38) (.n 7 (.s 7 34) (.s 7 31) (.g 2 21 7)) (.g 2 18 2)) (.s 3 31) (.g 34 34 2)) (.s
  3 3) (.g 11 21 6)) (.g 2 3 9)))) (.g 1 1 1)) (.s 40 45) (.g 9 18 2)) (.g 2 2 9)) (.n 1 (.n 45
  (.s 1 44) (.n 63 (.s 1 62) (.s 22 41) (.n 4 (.n 5 (.s 1 4) (.s 5 40) (.g 9 9 5)) (.s 4 41) (.g 9
  18 4))) (.g 9 18 2)) (.s 1 40) (.g 1 1 1)) (.n 61 (.n 1 (.s 1 61) (.n 21 (.n 23 (.s 21 23) (.s 1
  22) (.n 82 (.s 21 61) (.n 42 (.s 21 21) (.s 40 42) (.n 83 (.s 21 62) (.s 1 82) (.g 23 42 2)))
  (.g 23 41 2))) (.s 1 21) (.g 2 21 2)) (.g 1 1 1)) (.n 21 (.n 92 (.n 30 (.s 30 62) (.s 30 31) (.n
  71 (.s 21 71) (.s 31 40) (.n 23 (.s 21 23) (.n 1 (.n 45 (.s 1 44) (.s 22 23) (.g 9 18 2)) (.s 1
  22) (.g 1 1 1)) (.g 23 30 2)))) (.s 31 61) (.g 2 9 9)) (.s 21 40) (.g 2 21 2)) (.g 2 41 2)))

def tree11_94_91 : Tree :=
  .n 38 (.n 6 (.s 6 38) (.n 82 (.s 38 44) (.n 42 (.n 76 (.s 38 38) (.s 6 76) (.n 88 (.s 44 44) (.s
  6 82) (.n 80 (.s 38 42) (.s 40 40) (.n 60 (.n 16 (.s 16 44) (.s 6 16) (.n 28 (.n 46 (.n 56 (.s
  28 28) (.n 8 (.s 8 38) (.n 18 (.s 18 28) (.s 18 22) (.n 26 (.n 4 (.s 4 38) (.s 4 4) (.n 20 (.s
  20 26) (.s 20 20) (.g 20 20 4))) (.s 26 56) (.g 18 26 2))) (.g 8 62 2)) (.g 2 56 2)) (.s 6 40)
  (.g 16 46 2)) (.s 6 22) (.g 16 28 2))) (.s 22 60) (.g 2 60 2))))) (.s 40 42) (.g 2 42 2)) (.g 2
  62 2)) (.g 2 6 6)) (.n 28 (.n 16 (.s 16 28) (.s 16 22) (.n 8 (.n 36 (.s 8 28) (.n 20 (.s 8 20)
  (.s 20 20) (.n 58 (.n 50 (.s 8 50) (.n 4 (.s 4 4) (.s 4 36) (.n 72 (.s 28 44) (.s 22 50) (.g 16
  20 4))) (.g 16 16 2)) (.s 22 36) (.g 20 20 2))) (.g 2 16 2)) (.n 14 (.s 14 14) (.s 8 14) (.n 30
  (.n 46 (.n 48 (.n 60 (.s 30 30) (.s 22 38) (.n 80 (.n 34 (.s 34 46) (.n 6 (.n 42 (.s 6 42) (.s 8
  34) (.g 2 42 2)) (.s 6 34) (.g 2 6 6)) (.g 2 14 2)) (.s 40 40) (.g 2 60 2))) (.s 8 40) (.g 14 16
  2)) (.s 8 38) (.g 14 14 2)) (.s 8 22) (.g 14 30 2))) (.n 88 (.s 44 44) (.n 50 (.n 6 (.s 6 44)
  (.n 94 (.s 44 50) (.s 6 88) (.g 11 11 8)) (.g 2 6 6)) (.s 38 50) (.g 16 16 2)) (.g 8 62 2))))
  (.n 6 (.n 12 (.s 6 6) (.s 12 28) (.n 50 (.s 6 44) (.s 22 28) (.n 16 (.n 20 (.n 32 (.s 16 16) (.n
  4 (.s 4 16) (.s 4 28) (.g 2 12 4)) (.g 2 12 2)) (.s 20 20) (.g 12 20 2)) (.s 16 22) (.g 16 16
  2)))) (.s 6 22) (.g 2 6 6)) (.n 16 (.n 8 (.s 8 8) (.n 48 (.n 60 (.s 16 44) (.s 22 38) (.n 14 (.n
  32 (.s 16 16) (.s 8 32) (.n 7 (.s 7 7) (.n 1 (.n 4 (.s 4 44) (.s 4 4) (.n 15 (.s 1 14) (.s 7 8)
  (.g 11 15 4))) (.s 1 7) (.g 1 1 1)) (.g 7 7 2))) (.s 8 14) (.g 14 28 2))) (.s 8 40) (.g 2 28 2))
  (.g 2 8 2)) (.s 16 22) (.g 16 28 2))) (.n 18 (.n 9 (.s 9 9) (.n 31 (.n 49 (.s 18 31) (.s 9 40)
  (.n 20 (.n 10 (.s 10 10) (.n 1 (.n 5 (.n 4 (.s 1 4) (.n 6 (.s 1 5) (.s 4 6) (.g 6 38 2)) (.g 2
  11 4)) (.s 5 5) (.g 2 2 5)) (.s 1 9) (.g 1 1 1)) (.g 10 10 2)) (.s 20 20) (.g 11 20 2))) (.s 9
  22) (.g 2 11 2)) (.g 9 11 2)) (.s 18 22) (.g 2 18 2))

def tree11_94_92 : Tree :=
  .n 32 (.n 64 (.s 32 32) (.n 16 (.s 16 16) (.s 8 8) (.n 36 (.s 4 32) (.n 28 (.s 4 28) (.s 8 28)
  (.n 5 (.n 10 (.s 5 5) (.n 74 (.n 42 (.s 32 42) (.s 22 42) (.n 12 (.n 24 (.s 12 12) (.n 62 (.s 12
  62) (.n 48 (.n 70 (.s 4 70) (.s 8 62) (.n 26 (.s 26 48) (.s 10 26) (.g 26 26 2))) (.s 24 24) (.g
  2 28 2)) (.g 2 42 2)) (.g 2 24 2)) (.s 10 12) (.g 12 12 2))) (.s 10 64) (.g 28 28 2)) (.g 10 16
  2)) (.n 10 (.n 13 (.n 14 (.s 4 10) (.s 8 14) (.n 3 (.s 3 10) (.s 3 5) (.g 3 14 3))) (.s 5 8) (.g
  13 13 2)) (.s 5 5) (.g 10 16 2)) (.g 5 5 2))) (.g 2 16 2))) (.g 2 44 2)) (.n 24 (.n 64 (.n 40
  (.s 24 40) (.s 8 32) (.n 20 (.s 4 20) (.n 12 (.s 12 12) (.s 8 12) (.n 10 (.n 14 (.s 4 10) (.s 8
  14) (.g 12 14 2)) (.s 10 10) (.g 10 12 2))) (.g 2 20 2))) (.s 32 32) (.g 2 44 2)) (.s 8 24) (.g
  2 24 2)) (.n 6 (.n 12 (.s 6 6) (.n 24 (.n 10 (.s 4 6) (.s 10 12) (.n 30 (.s 6 24) (.s 8 22) (.g
  2 10 2))) (.s 12 12) (.g 2 24 2)) (.g 2 12 2)) (.n 3 (.n 7 (.s 3 4) (.n 13 (.n 16 (.s 3 13) (.s
  6 16) (.n 10 (.s 3 10) (.n 1 (.s 1 3) (.s 1 6) (.n 5 (.n 20 (.n 25 (.s 5 20) (.n 33 (.s 13 20)
  (.s 8 25) (.g 2 33 1)) (.g 1 25 2)) (.s 10 10) (.g 1 1 2)) (.s 5 5) (.g 2 5 1))) (.g 10 16 2)))
  (.s 6 7) (.g 13 13 2)) (.g 7 7 2)) (.s 3 3) (.g 2 3 3)) (.n 30 (.n 26 (.s 4 26) (.n 52 (.n 56
  (.s 4 52) (.n 82 (.s 30 52) (.s 26 56) (.g 32 32 2)) (.g 6 32 2)) (.s 26 26) (.g 2 32 2)) (.g 2
  6 2)) (.s 8 22) (.g 6 6 2)))

def tree11_94_93 : Tree :=
  .n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9) (.n 5 (.s 4 5) (.s 5 13) (.n 31 (.n 35 (.s 4 31) (.s 13 22)
  (.n 40 (.s 9 31) (.s 18 22) (.n 11 (.n 15 (.s 4 11) (.n 3 (.n 28 (.s 3 28) (.s 13 15) (.g 2 8
  2)) (.s 3 15) (.g 3 5 3)) (.g 2 15 2)) (.s 11 11) (.g 11 11 2)))) (.s 13 18) (.g 5 8 2))) (.g 8
  18 2)) (.g 13 13 2)) (.n 13 (.n 18 (.n 31 (.s 13 18) (.s 9 22) (.n 11 (.n 5 (.s 5 13) (.n 24 (.s
  11 13) (.n 14 (.s 4 14) (.s 5 9) (.n 12 (.n 46 (.n 1 (.s 1 11) (.n 64 (.s 18 46) (.n 40 (.n 63
  (.n 51 (.s 11 40) (.n 17 (.s 4 13) (.s 5 17) (.n 52 (.s 11 52) (.s 1 51) (.g 17 17 2))) (.g 2 31
  2)) (.s 1 63) (.g 14 31 2)) (.s 24 40) (.g 8 14 2)) (.g 2 44 2)) (.g 8 14 1)) (.s 22 24) (.g 14
  14 2)) (.s 12 12) (.g 12 14 2))) (.g 2 24 2)) (.g 5 8 2)) (.s 11 11) (.g 2 11 2))) (.s 9 9) (.g
  8 18 2)) (.s 9 13) (.g 13 13 2)) (.n 35 (.n 70 (.s 35 35) (.n 92 (.n 88 (.s 4 88) (.n 18 (.n 17
  (.s 17 18) (.n 36 (.s 18 18) (.n 71 (.n 39 (.s 4 35) (.s 17 22) (.n 19 (.n 90 (.s 19 71) (.n 53
  (.s 18 35) (.s 17 36) (.n 73 (.s 19 73) (.s 17 73) (.g 2 53 2))) (.g 9 9 8)) (.s 17 19) (.g 2 19
  2))) (.s 17 71) (.g 9 44 2)) (.g 9 9 2)) (.g 9 17 2)) (.s 18 70) (.g 8 18 2)) (.g 8 8 8)) (.s 22
  70) (.g 2 9 9)) (.g 8 44 2)) (.n 13 (.n 70 (.n 17 (.s 4 13) (.n 83 (.s 13 70) (.n 18 (.n 34 (.n
  36 (.s 18 18) (.n 57 (.s 13 57) (.s 22 35) (.n 30 (.s 4 30) (.n 31 (.s 13 18) (.n 66 (.s 4 66)
  (.s 17 66) (.n 6 (.n 3 (.s 3 3) (.n 28 (.s 6 28) (.s 3 28) (.g 2 8 2)) (.g 8 9 3)) (.s 6 30) (.g
  6 6 6))) (.g 8 31 2)) (.g 9 30 2))) (.g 9 9 2)) (.s 17 17) (.g 8 8 2)) (.s 17 18) (.g 8 18 2))
  (.g 2 9 8)) (.g 9 17 2)) (.s 35 35) (.g 8 44 2)) (.s 13 22) (.g 13 13 2)) (.g 8 9 2))

def tree11_94_94 : Tree :=
  .n 32 (.n 24 (.s 8 24) (.n 64 (.s 32 32) (.n 40 (.s 8 32) (.s 24 40) (.n 20 (.n 12 (.s 8 12) (.s
  12 12) (.n 42 (.n 10 (.s 10 10) (.n 74 (.s 32 42) (.s 10 64) (.g 12 44 2)) (.g 10 12 2)) (.s 22
  42) (.g 12 12 2))) (.s 4 20) (.g 2 20 2))) (.g 2 44 2)) (.g 2 24 2)) (.n 64 (.n 16 (.s 8 8) (.s
  16 16) (.n 10 (.n 18 (.s 8 10) (.s 4 18) (.n 54 (.s 10 54) (.s 22 32) (.g 18 18 2))) (.s 10 22)
  (.g 10 16 2))) (.s 32 32) (.g 2 44 2)) (.n 1 (.n 7 (.s 1 7) (.n 3 (.n 11 (.s 3 8) (.s 4 7) (.n
  15 (.n 12 (.s 3 12) (.n 24 (.n 14 (.s 1 14) (.s 7 7) (.n 34 (.n 31 (.s 3 31) (.n 43 (.n 40 (.s 3
  40) (.n 52 (.n 76 (.s 24 52) (.n 64 (.n 61 (.s 3 61) (.n 18 (.s 3 15) (.s 4 18) (.n 68 (.s 34
  34) (.s 7 61) (.g 18 32 2))) (.g 11 32 2)) (.s 12 64) (.g 2 44 2)) (.g 14 44 2)) (.s 12 40) (.g
  2 32 2)) (.g 11 11 2)) (.s 12 31) (.g 11 14 2)) (.g 2 11 2)) (.s 12 22) (.g 2 14 2))) (.s 12 12)
  (.g 2 24 2)) (.g 2 12 2)) (.s 7 15) (.g 11 15 2))) (.s 3 4) (.g 2 3 3)) (.g 7 7 2)) (.n 3 (.n 5
  (.s 3 5) (.s 1 4) (.n 21 (.n 13 (.s 8 13) (.n 9 (.n 12 (.s 3 9) (.s 1 12) (.g 2 12 2)) (.s 4 9)
  (.g 5 9 2)) (.g 13 13 2)) (.s 1 21) (.g 5 21 2))) (.s 1 3) (.g 2 3 3)) (.n 11 (.n 3 (.s 3 8) (.n
  25 (.n 33 (.s 8 25) (.n 55 (.n 19 (.s 8 11) (.s 3 19) (.n 30 (.s 25 30) (.s 3 30) (.g 2 19 1)))
  (.s 22 33) (.g 2 44 1)) (.g 2 33 1)) (.s 3 22) (.g 1 25 2)) (.g 3 32 1)) (.s 11 11) (.g 1 1 1)))

def tree11_94_95 : Tree :=
  .n 44 (.n 11 tree11_94_86 (.s 11 11) (.n 40 (.n 4 (.s 4 40) tree11_94_88 (.n 42 tree11_94_89 (.n
  20 (.s 20 20) (.s 20 22) (.n 84 (.s 40 44) (.s 42 42) (.n 64 (.n 24 (.s 24 40) (.n 46 (.n 18 (.s
  18 46) (.s 18 24) (.n 48 (.n 8 (.s 8 40) (.n 30 (.n 16 (.s 16 30) (.s 8 8) (.n 32 (.s 32 32) (.s
  8 24) (.g 16 32 4))) (.s 8 22) (.g 18 30 4)) (.g 4 8 8)) (.s 24 24) (.g 18 48 2))) (.s 22 24)
  (.g 20 46 2)) (.g 2 4 2)) (.s 22 42) (.g 2 64 2)))) (.g 2 4 4))) (.n 62 (.n 31 (.s 31 31) (.n 18
  (.s 18 44) (.s 18 22) tree11_94_90) (.g 2 11 2)) (.s 22 40) tree11_94_91) (.g 11 11 2))) (.s 22
  22) (.n 4 (.n 8 (.s 4 4) tree11_94_92 tree11_94_93) (.n 8 tree11_94_94 (.s 4 4) (.n 18 (.n 6 (.n
  24 (.s 6 18) (.n 28 (.n 34 (.s 6 28) (.n 12 (.s 6 6) (.s 12 12) (.n 38 (.n 32 (.s 6 32) (.n 64
  (.n 70 (.s 6 64) (.n 92 (.s 28 64) (.s 22 70) (.g 8 12 8)) (.g 8 44 2)) (.s 32 32) (.g 2 44 2))
  (.g 2 12 2)) (.s 4 34) (.g 8 12 2))) (.g 8 8 2)) (.s 4 24) (.g 2 8 2)) (.g 2 24 2)) (.n 28 (.n
  10 (.s 10 18) (.s 4 6) (.n 16 (.n 36 (.s 18 18) (.n 34 (.s 16 18) (.n 72 (.n 38 (.n 70 (.n 88
  (.s 16 72) (.n 90 (.s 18 72) (.n 76 (.s 38 38) (.n 82 (.n 94 (.n 64 (.s 18 64) (.n 24 (.s 24 70)
  (.s 24 64) (.g 2 24 2)) (.g 2 44 2)) (.s 4 90) (.g 2 2 10)) (.s 6 76) (.g 2 8 8)) (.g 2 2 8))
  (.g 8 10 8)) (.g 8 8 8)) (.s 34 36) (.g 8 44 2)) (.s 4 34) (.g 10 10 2)) (.s 36 36) (.g 10 44
  2)) (.g 8 8 2)) (.g 8 10 2)) (.s 6 16) (.g 10 16 2))) (.s 6 22) (.g 2 8 2)) (.n 26 (.n 13 (.s 13
  13) (.n 9 (.s 9 9) (.s 4 9) (.n 17 (.n 35 (.s 17 18) (.s 13 22) (.g 8 9 2)) (.s 4 13) (.g 9 17
  2))) (.g 13 13 2)) (.s 4 22) (.g 2 6 2))) (.s 4 18) (.g 8 18 2))) (.g 4 4 4))

def tree11_94 : Tree :=
  (.n 2 (.n 4 (.s 2 2) (.n 8 tree11_94_10 (.s 4 4) (.n 1 (.s 1 1) tree11_94_13 (.n 18 tree11_94_14
  tree11_94_15 (.g 1 8 1)))) (.n 44 tree11_94_22 (.n 1 (.s 1 1) tree11_94_31 tree11_94_32) (.g 4 4
  4))) tree11_94_65 (.n 22 tree11_94_80 tree11_94_95 (.g 2 2 2)))

def tree12_104_0 : Tree :=
  .n 70 (.n 72 (.s 2 70) (.n 62 (.s 8 62) (.s 10 62) (.n 5 (.n 1 (.s 1 1) (.n 68 (.s 2 68) (.s 4
  68) (.n 3 (.s 2 3) (.s 1 3) (.n 16 (.s 8 8) (.n 35 (.s 35 35) (.n 26 (.n 32 (.n 31 (.s 5 26) (.s
  4 31) (.n 64 (.s 32 32) (.s 16 64) (.g 3 31 3))) (.s 16 16) (.g 6 32 3)) (.s 10 16) (.g 6 26 3))
  (.g 3 35 3)) (.g 16 16 3)))) (.g 1 1 6)) (.s 5 5) (.g 6 6 5))) (.g 6 6 6)) (.s 10 70) (.n 5 (.n
  3 (.s 2 3) (.n 1 (.s 1 1) (.s 1 3) (.n 7 (.s 2 5) (.s 3 4) (.n 77 (.n 84 (.n 72 (.s 5 72) (.n 82
  (.s 2 82) (.s 10 72) (.g 6 6 7)) (.g 6 6 6)) (.s 4 80) (.g 7 7 7)) (.s 3 77) (.g 1 6 7)))) (.n
  20 (.n 7 (.s 2 5) (.n 40 (.s 20 20) (.s 40 40) (.n 73 (.n 76 (.n 84 (.s 8 76) (.s 4 80) (.n 14
  (.n 12 (.s 2 12) (.n 18 (.s 2 18) (.n 34 (.s 14 20) (.n 36 (.n 27 (.n 37 (.s 36 37) (.n 103 (.s
  27 76) (.n 66 (.n 39 (.s 27 39) (.n 51 (.n 87 (.s 14 73) (.s 7 80) (.n 24 (.s 24 27) (.s 10 24)
  (.g 3 24 6))) (.s 12 39) (.g 3 51 3)) (.g 3 6 3)) (.s 37 66) (.g 3 3 6)) (.g 3 70 3)) (.g 3 37
  3)) (.s 7 27) (.g 27 27 3)) (.s 18 18) (.g 3 3 3)) (.g 6 34 3)) (.g 6 18 6)) (.g 12 12 6)) (.s 4
  10) (.g 14 40 3))) (.s 4 76) (.g 6 40 3)) (.s 7 73) (.g 3 40 3))) (.g 3 7 6)) (.s 10 10) (.g 20
  20 3))) (.s 5 5) (.g 5 5 6))

def tree12_104_1 : Tree :=
  .n 3 (.n 5 (.s 2 3) (.s 5 5) (.n 7 (.s 7 7) (.n 11 (.s 3 8) (.s 4 7) (.n 17 (.s 3 14) (.s 7 10)
  (.n 1 (.s 1 1) (.n 9 (.n 60 (.n 62 (.s 2 60) (.n 72 (.n 70 (.s 2 70) (.n 71 (.n 73 (.s 2 71) (.n
  83 (.n 74 (.s 2 72) (.s 1 73) (.n 12 (.s 2 12) (.n 18 (.s 9 9) (.n 82 (.n 84 (.s 2 82) (.n 85
  (.s 2 83) (.s 1 84) (.n 30 (.s 30 30) (.s 12 18) (.g 5 30 5))) (.g 17 17 5)) (.s 12 70) (.g 5 17
  6)) (.g 6 18 5)) (.g 12 12 5))) (.s 10 73) (.g 6 17 6)) (.g 6 17 5)) (.s 1 70) (.g 5 6 6)) (.g 5
  5 6)) (.s 10 62) (.g 5 17 5)) (.g 6 6 5)) (.n 61 (.n 70 (.s 9 61) (.s 10 60) (.g 5 5 6)) (.s 1
  60) (.g 5 6 5)) (.g 5 5 5)) (.s 1 9) (.g 9 11 6)) (.g 1 6 1)))) (.g 5 5 7))) (.n 1 (.s 1 1) (.s
  1 3) (.n 12 (.s 2 12) (.n 22 (.s 8 14) (.s 10 12) (.g 6 6 1)) (.g 1 1 1))) (.n 7 (.s 7 7) (.n 17
  (.n 25 (.s 8 17) (.n 15 (.s 2 15) (.s 10 15) (.n 5 (.n 35 (.n 18 (.s 17 18) (.s 7 18) (.n 32 (.n
  21 (.s 14 21) (.s 4 21) (.n 13 (.s 5 8) (.n 9 (.s 5 9) (.s 4 9) (.n 12 (.s 2 12) (.s 12 13) (.n
  38 (.n 1 (.s 1 1) (.n 36 (.s 2 36) (.n 72 (.n 37 (.s 2 35) (.s 1 36) (.n 76 (.s 38 38) (.n 104
  (.s 32 72) (.n 51 (.n 79 (.n 41 (.s 38 41) (.n 49 (.s 2 49) (.s 13 36) (.n 16 (.s 2 14) (.s 16
  25) (.g 3 16 3))) (.g 9 41 3)) (.s 25 79) (.g 12 37 3)) (.s 25 51) (.g 3 18 3)) (.g 37 37 3))
  (.g 9 37 3))) (.s 36 36) (.g 21 21 3)) (.g 3 3 3)) (.g 1 1 1)) (.s 13 25) (.g 12 38 3)))) (.n 37
  (.s 2 35) (.n 46 (.s 14 32) (.n 44 (.n 36 (.s 8 36) (.s 10 36) (.g 3 3 3)) (.s 7 37) (.g 6 44
  3)) (.g 3 13 3)) (.g 13 37 3)))) (.s 7 25) (.g 18 32 3))) (.s 10 25) (.g 15 35 3)) (.s 5 5) (.g
  15 15 5))) (.g 25 25 3)) (.s 7 10) (.g 3 17 6)) (.g 3 7 7))

def tree12_104_2 : Tree :=
  .n 96 (.n 93 (.s 3 93) (.n 98 (.s 2 96) (.n 103 (.s 7 96) (.n 94 (.s 2 94) (.s 1 93) (.n 99 (.s
  3 96) (.s 1 98) (.n 11 (.s 3 8) (.n 22 (.n 44 (.s 22 22) (.n 104 (.s 8 96) (.s 1 103) (.n 49 (.n
  16 (.s 8 8) (.n 27 (.s 22 27) (.s 11 16) (.g 27 27 5)) (.g 16 38 5)) (.s 44 49) (.g 5 49 5)))
  (.g 5 44 5)) (.s 11 11) (.g 22 22 5)) (.g 11 38 5)))) (.g 15 38 5)) (.g 10 38 5)) (.g 5 38 5))
  (.n 90 (.n 93 (.s 3 90) (.n 98 (.s 8 90) (.n 82 (.s 8 82) (.s 14 82) (.n 16 (.s 8 8) (.n 17 (.n
  22 (.n 87 (.s 3 87) (.s 6 87) (.n 32 (.n 92 (.s 2 90) (.s 1 92) (.n 102 (.s 12 90) (.s 4 98) (.n
  79 (.s 3 76) (.s 14 79) (.n 24 (.s 2 22) (.n 84 (.s 8 76) (.s 9 84) (.n 29 (.s 3 29) (.n 25 (.s
  3 22) (.s 1 24) (.n 100 (.n 103 (.s 3 100) (.n 49 (.s 17 32) (.s 49 49) (.n 104 (.n 28 (.s 28
  76) (.s 1 28) (.n 88 (.s 2 88) (.n 44 (.s 12 32) (.s 44 44) (.n 99 (.n 23 (.s 23 76) (.s 1 23)
  (.n 78 (.s 2 76) (.n 39 (.s 7 32) (.s 39 39) (.n 13 (.n 94 (.n 21 (.s 8 13) (.n 26 (.s 13 13)
  (.n 47 (.s 47 47) (.s 21 26) (.g 5 47 5)) (.g 26 26 5)) (.g 21 21 5)) (.s 1 93) (.g 5 39 5)) (.s
  1 13) (.g 13 39 5))) (.g 5 23 5))) (.s 1 98) (.g 5 44 5))) (.g 10 28 5))) (.s 1 103) (.g 5 49
  5))) (.g 15 38 5)) (.s 4 96) (.g 25 25 5))) (.g 5 29 5))) (.g 5 24 5))))) (.s 16 16) (.g 5 32
  5))) (.s 6 16) (.g 10 22 5)) (.s 1 16) (.g 15 17 5)) (.g 16 16 5))) (.g 10 38 5)) (.g 5 38 5))
  (.s 6 90) (.g 20 20 5)) (.n 23 (.n 31 (.s 8 23) (.n 30 (.s 7 23) (.s 1 30) (.n 16 (.s 7 16) (.n
  17 (.n 93 (.s 17 76) (.n 84 (.s 8 76) (.s 9 84) (.n 29 (.s 12 17) (.n 60 (.n 99 (.s 23 76) (.s 6
  93) (.n 34 (.s 17 17) (.n 37 (.s 23 37) (.s 6 31) (.n 92 (.n 75 (.s 17 75) (.n 41 (.n 44 (.s 3
  41) (.s 31 44) (.g 5 44 5)) (.s 34 41) (.g 5 41 5)) (.g 5 20 5)) (.s 1 92) (.g 5 37 5))) (.g 15
  34 5))) (.s 29 31) (.g 5 5 5)) (.g 5 29 5))) (.g 5 38 5)) (.s 1 16) (.n 84 (.s 8 76) (.n 70 (.n
  93 (.s 23 70) (.s 9 84) (.g 5 38 5)) (.s 14 70) (.g 5 15 5)) (.g 17 17 5))) (.g 16 30 5))) (.g
  15 31 5)) (.s 4 19) (.g 23 23 5))

def tree12_104_3 : Tree :=
  .n 74 (.s 2 74) (.n 70 (.n 68 (.s 2 68) (.s 6 68) (.n 9 (.s 2 7) (.n 13 (.n 78 (.s 2 76) (.s 4
  74) (.n 18 (.n 14 (.s 7 7) (.n 23 (.n 60 (.n 15 (.s 2 13) (.s 1 14) (.n 3 (.n 75 (.n 80 (.n 83
  (.s 3 80) (.s 9 74) (.n 28 (.n 73 (.s 2 73) (.s 1 73) (.n 20 (.s 2 18) (.s 6 14) (.n 88 (.s 8
  80) (.s 14 74) (.n 37 (.s 23 37) (.s 37 37) (.n 11 (.s 2 11) (.n 85 (.n 92 (.s 7 85) (.n 25 (.s
  2 23) (.s 11 14) (.n 46 (.s 18 28) (.s 46 46) (.n 101 (.n 93 (.s 8 85) (.s 1 92) (.n 38 (.s 38
  38) (.n 19 (.n 95 (.s 19 76) (.n 98 (.s 3 98) (.s 6 92) (.n 24 (.n 103 (.s 2 101) (.s 11 92) (.n
  32 (.s 8 24) (.s 6 32) (.n 21 (.s 2 19) (.s 21 74) (.g 21 32 5)))) (.s 14 24) (.g 24 24 5))) (.g
  20 25 5)) (.s 19 19) (.g 19 19 5)) (.g 5 38 5))) (.s 9 92) (.g 5 46 5)))) (.g 5 37 5)) (.s 11
  74) (.g 15 20 5)) (.n 12 (.n 98 (.s 18 80) (.n 92 (.s 12 80) (.s 6 92) (.g 5 37 5)) (.g 11 37
  5)) (.s 6 6) (.g 11 12 5))))))) (.s 14 14) (.g 5 28 5))) (.s 6 74) (.g 15 15 5)) (.s 1 74) (.g
  10 15 5)) (.s 1 3) (.g 3 15 5))) (.s 14 60) (.g 5 5 5)) (.s 9 14) (.g 5 23 5)) (.g 14 14 5)) (.s
  9 9) (.g 10 18 5))) (.s 4 9) (.g 5 13 5)) (.g 9 9 5))) (.s 4 70) (.g 10 10 5)) (.n 12 (.n 14 (.s
  2 12) (.n 19 (.s 7 12) (.n 15 (.s 7 8) (.s 1 14) (.n 9 (.s 2 7) (.n 20 (.s 8 12) (.s 1 19) (.n
  38 (.s 38 38) (.s 19 19) (.n 3 tree12_104_2 (.s 1 3) (.g 3 5 3)))) (.g 9 15 5))) (.g 5 19 5))
  (.g 10 14 5)) (.s 6 6) (.g 12 12 5))

def tree12_104_4 : Tree :=
  .n 22 (.n 60 (.n 11 (.s 11 11) (.n 27 (.n 77 (.s 7 70) (.s 1 76) (.n 15 (.s 2 15) (.s 1 15) (.n
  80 (.n 20 (.s 2 20) (.s 4 16) (.n 92 (.s 12 80) (.s 16 76) (.n 32 (.n 38 (.s 22 38) (.s 38 38)
  (.n 3 (.n 87 (.s 7 80) (.s 11 76) (.n 13 (.n 21 (.s 8 13) (.n 93 (.s 13 80) (.n 25 (.s 2 25) (.s
  4 21) (.n 97 (.s 17 80) (.s 4 93) (.n 42 (.n 9 (.s 2 7) (.n 18 (.s 18 42) (.s 9 9) (.n 24 (.s 2
  22) (.n 29 (.s 2 27) (.n 100 (.n 103 (.s 3 100) (.n 102 (.s 2 100) (.s 1 102) (.n 47 (.s 13 47)
  (.s 29 47) (.g 5 47 5))) (.g 15 38 5)) (.s 24 76) (.g 25 25 5)) (.g 18 29 5)) (.g 18 24 5))) (.g
  9 38 5)) (.s 21 21) (.g 5 42 5)))) (.g 5 38 5)) (.g 21 21 5)) (.n 9 (.s 2 7) (.s 4 9) (.n 64 (.s
  32 32) (.n 68 (.s 2 68) (.s 4 64) (.g 9 9 5)) (.g 5 9 5))) (.n 14 (.s 2 12) (.n 19 (.s 2 17) (.n
  24 (.s 2 22) (.n 68 (.s 2 68) (.n 90 (.n 98 (.s 8 90) (.n 25 (.s 2 25) (.s 1 24) (.n 95 (.n 34
  (.s 2 32) (.s 34 34) (.n 97 (.s 2 95) (.s 1 97) (.g 13 34 5))) (.s 19 76) (.g 20 25 5))) (.g 10
  38 5)) (.s 14 76) (.g 20 20 5)) (.g 5 13 5)) (.g 13 24 5)) (.g 13 19 5)) (.g 13 14 5)))) (.s 1
  3) (.g 3 5 3))) (.s 16 16) (.g 10 32 5)))) (.s 4 76) (.g 15 15 5)))) (.s 11 16) (.g 5 27 5)) (.g
  11 11 5)) (.s 16 60) (.g 5 5 5)) (.s 6 16) (.g 10 22 5)

def tree12_104_5 : Tree :=
  .n 14 (.n 28 (.s 14 14) (.n 7 (.s 7 7) (.s 1 6) (.n 12 (.s 2 12) (.s 1 11) (.n 31 (.n 18 (.s 13
  18) (.n 64 (.n 67 (.s 3 64) (.n 95 (.s 31 64) (.s 28 67) (.g 10 15 7)) (.g 5 12 5)) (.s 18 64)
  (.g 7 7 5)) (.g 15 18 5)) (.n 62 (.n 60 (.s 2 60) (.n 64 (.s 2 62) (.s 4 60) (.g 7 7 5)) (.g 5 5
  5)) (.s 31 31) (.g 5 7 5)) (.n 86 (.n 88 (.s 2 86) (.s 6 82) (.g 7 31 5)) (.s 4 82) (.g 5 31
  5))))) (.g 5 28 5)) (.n 28 (.n 41 (.s 13 28) (.s 41 41) (.n 96 (.n 98 (.s 2 96) (.s 16 82) (.n 7
  (.n 103 (.s 7 96) (.s 21 82) (.n 12 (.n 48 (.s 48 48) (.n 24 (.s 12 12) (.s 24 24) (.g 24 24 5))
  (.g 5 48 5)) (.s 1 11) (.g 12 41 5))) (.s 1 6) (.g 7 41 5))) (.s 14 82) (.g 5 41 5))) (.s 14 14)
  (.g 5 28 5)) (.n 12 (.n 78 (.n 75 (.s 3 75) (.n 80 (.s 2 78) (.n 74 (.n 79 (.n 20 (.s 8 12) (.s
  1 20) (.n 84 (.n 90 (.s 12 78) (.n 25 (.s 12 13) (.s 1 25) (.n 89 (.n 81 (.s 2 79) (.s 1 80) (.n
  17 (.n 19 (.s 2 17) (.n 18 (.n 23 (.n 60 (.s 18 60) (.n 86 (.s 2 84) (.s 4 82) (.n 22 (.n 100
  (.s 22 78) (.n 39 (.s 17 22) (.s 21 39) (.n 99 (.n 91 (.s 2 89) (.s 1 90) (.n 36 (.s 13 23) (.n
  37 (.s 37 37) (.s 1 36) (.n 101 (.s 2 99) (.s 1 100) (.g 14 37 5))) (.g 5 36 5))) (.s 1 99) (.g
  10 39 5))) (.g 25 25 5)) (.s 1 21) (.g 14 22 5))) (.g 5 5 5)) (.s 4 19) (.g 10 23 5)) (.s 1 18)
  (.g 15 18 5)) (.g 14 19 5)) (.s 1 16) (.g 14 17 5))) (.s 1 89) (.g 14 25 5))) (.g 20 20 5)) (.s
  4 80) (.g 14 20 5))) (.s 1 79) (.g 14 15 5)) (.s 1 74) (.g 10 14 5)) (.g 15 15 5)) (.g 10 15 5))
  (.s 4 78) (.g 14 14 5)) (.s 1 11) (.g 12 14 5))

def tree12_104_6 : Tree :=
  .n 26 (.n 13 (.s 13 13) (.n 24 (.s 2 24) (.s 11 13) (.n 98 (.n 95 (.s 3 95) (.s 13 82) (.n 7 (.n
  9 (.s 2 7) (.s 4 9) (.n 83 (.n 100 (.s 2 98) (.n 75 (.s 8 75) (.n 80 (.s 3 80) (.n 104 (.n 64
  (.n 40 (.s 40 64) (.s 40 40) (.g 5 40 5)) (.s 11 64) (.g 5 9 5)) (.s 4 100) (.g 5 9 9)) (.g 15
  15 5)) (.g 10 15 5)) (.g 5 5 9)) (.s 1 82) (.g 9 24 5))) (.s 1 6) (.g 10 15 7))) (.s 16 82) (.g
  24 24 5))) (.g 13 13 5)) (.n 13 (.n 83 (.n 70 (.s 13 70) (.n 80 (.s 3 80) (.n 86 (.s 3 83) (.s 4
  82) (.n 91 (.s 8 83) (.s 11 80) (.n 96 (.s 13 83) (.s 16 80) (.n 41 (.n 9 (.n 18 (.s 9 9) (.n 36
  (.n 23 (.s 13 23) (.n 7 (.s 2 7) (.s 1 6) (.n 34 (.s 2 34) (.s 11 23) (.g 7 34 5))) (.g 23 23
  5)) (.s 18 18) (.g 5 36 5)) (.g 18 18 5)) (.n 18 (.n 23 (.s 18 23) (.n 36 (.s 18 18) (.n 20 (.s
  2 18) (.s 1 20) (.n 85 (.s 2 83) (.n 101 (.s 18 83) (.s 16 85) (.n 46 (.n 39 (.s 2 39) (.s 16
  23) (.n 12 (.n 14 (.s 2 12) (.s 9 14) (.n 37 (.s 37 46) (.s 1 36) (.g 14 37 5))) (.s 1 11) (.g
  12 39 5))) (.s 23 23) (.g 5 46 5))) (.g 15 20 5))) (.g 5 36 5)) (.g 23 23 5)) (.s 9 9) (.g 18 18
  5)) (.n 32 (.n 64 (.s 32 32) (.s 6 64) (.g 5 9 5)) (.s 6 26) (.g 9 32 5))) (.s 41 41) (.g 5 41
  5))))) (.g 15 15 5)) (.g 5 15 5)) (.s 1 82) tree12_104_5) (.s 13 13) (.g 13 13 5)) (.n 81 (.n 86
  (.n 78 (.s 3 78) (.s 4 78) (.n 83 (.s 2 81) (.s 1 82) (.n 7 (.n 14 (.s 7 7) (.n 18 (.n 88 (.s 2
  86) (.s 6 82) (.n 12 (.n 19 (.s 7 12) (.n 93 (.s 7 86) (.s 11 82) (.n 38 (.n 20 (.s 2 18) (.s 1
  19) (.n 96 (.n 98 (.s 2 96) (.s 16 82) (.n 22 (.n 24 (.s 2 22) (.n 43 (.s 38 43) (.s 19 24) (.g
  5 43 5)) (.g 24 24 5)) (.s 1 21) (.g 22 26 5))) (.s 14 82) (.g 20 26 5))) (.s 19 19) (.g 5 38
  5))) (.g 19 19 5)) (.s 1 11) (.g 12 26 5))) (.s 4 14) (.g 10 18 5)) (.g 14 14 5)) (.s 1 6) (.g 7
  26 5)))) (.s 4 82) (.g 10 26 5)) (.s 1 81) (.g 5 26 5))

def tree12_104_7 : Tree :=
  .n 98 (.n 80 (.s 18 80) (.n 85 (.s 13 85) (.n 90 (.s 8 90) (.n 95 (.s 3 95) (.n 100 (.s 2 98)
  (.n 86 (.s 12 86) (.s 1 85) (.n 31 (.s 13 18) (.n 91 (.s 7 91) (.s 1 90) (.n 36 (.s 18 18) (.n
  101 (.s 3 98) (.s 1 100) (.n 9 (.s 2 7) (.n 23 (.n 46 (.s 23 23) (.n 75 (.s 23 75) (.n 60 (.n 39
  (.s 12 27) (.s 36 39) (.n 94 (.n 92 (.s 2 92) (.s 46 46) (.n 37 (.s 23 37) (.s 1 36) (.g 5 37
  5))) (.s 1 94) (.g 5 39 5))) (.s 14 46) (.g 5 5 5)) (.g 5 20 5)) (.g 5 46 5)) (.s 9 14) (.g 5 23
  5)) (.n 32 (.n 64 (.s 32 32) (.s 16 64) (.g 5 9 5)) (.s 1 31) (.g 9 32 5)))) (.g 5 36 5))) (.g 5
  31 5))) (.g 15 35 5)) (.g 10 35 5)) (.g 5 35 5)) (.g 5 30 5)) (.g 5 25 5)) (.n 49 (.s 22 27) (.s
  49 49) (.n 104 (.n 92 (.s 12 92) (.s 6 92) (.n 37 (.n 97 (.s 7 97) (.s 1 97) (.n 42 (.n 60 (.s
  18 42) (.n 102 (.s 2 102) (.s 4 98) (.n 26 (.s 8 18) (.n 47 (.n 39 (.s 2 37) (.s 21 39) (.n 94
  (.s 47 47) (.s 4 94) (.g 5 39 5))) (.s 21 26) (.g 5 47 5)) (.g 26 26 5))) (.g 5 5 5)) (.s 21 21)
  (.g 5 42 5))) (.s 16 21) (.g 5 37 5))) (.s 6 98) (.g 5 49 5))) (.n 24 (.s 2 22) (.n 38 (.n 60
  (.s 22 38) (.n 65 (.s 27 38) (.n 36 (.s 2 36) (.s 24 36) (.n 39 (.s 12 27) (.s 21 39) (.n 19 (.s
  2 17) (.n 43 (.n 70 (.s 27 43) (.n 91 (.n 94 (.s 3 91) (.s 24 70) (.g 5 39 5)) (.s 21 70) (.g 5
  36 5)) (.g 5 15 5)) (.s 19 24) (.g 5 43 5)) (.n 89 (.n 29 (.s 2 27) (.n 91 (.s 2 89) (.n 43 (.n
  70 (.s 27 43) (.s 21 70) (.g 5 15 5)) (.s 14 29) (.g 5 43 5)) (.g 5 36 5)) (.g 19 29 5)) (.s 24
  65) (.g 19 20 5))))) (.g 5 10 5)) (.g 5 5 5)) (.s 14 24) (.g 10 38 5)) (.g 24 24 5))

def tree12_104_8 : Tree :=
  .n 78 (.n 70 (.s 8 70) (.n 85 (.s 7 78) (.n 90 (.s 12 78) (.n 95 (.s 17 78) (.n 100 (.s 22 78)
  (.n 49 (.s 22 27) (.s 21 49) (.n 3 (.n 104 (.n 86 (.s 8 78) (.s 1 85) (.n 26 (.s 26 78) (.n 13
  (.n 65 (.s 13 65) (.n 96 (.s 8 96) (.s 1 95) (.n 101 (.s 3 101) (.s 1 100) (.n 44 (.s 17 27) (.s
  21 44) (.n 99 (.n 91 (.s 8 91) (.s 1 90) (.n 14 (.s 2 12) (.n 18 (.n 31 (.s 13 18) (.n 60 (.s 18
  60) (.n 46 (.n 23 (.s 23 23) (.n 32 (.s 32 46) (.s 1 31) (.n 9 (.s 2 7) (.s 9 14) (.g 9 32 5)))
  (.g 23 23 5)) (.s 14 46) (.g 5 46 5)) (.g 5 5 5)) (.g 5 31 5)) (.s 4 14) (.g 18 18 5)) (.n 32
  (.n 37 (.n 69 (.s 32 37) (.s 1 69) (.g 5 14 5)) (.s 11 26) (.g 14 37 5)) (.s 6 26) (.g 14 32
  5)))) (.s 1 99) (.g 5 44 5))))) (.g 5 10 5)) (.s 13 13) (.g 13 13 5)) (.g 10 26 5))) (.s 4 100)
  (.g 5 49 5)) (.s 1 3) (.g 3 49 3))) (.g 25 25 5)) (.g 20 25 5)) (.g 15 25 5)) (.g 10 25 5)) (.g
  5 15 5)) (.n 39 (.s 12 27) (.s 39 39) (.n 94 (.n 99 (.n 72 (.s 22 72) (.s 6 72) (.n 3 (.n 14 (.s
  2 12) (.n 13 (.n 92 (.s 2 92) (.s 14 78) (.n 37 (.n 74 (.s 37 37) (.s 4 74) (.n 19 (.s 2 17) (.n
  97 (.s 2 97) (.s 19 78) (.n 42 (.n 79 (.s 37 42) (.s 1 78) (.n 24 (.s 2 22) (.n 102 (.s 3 99)
  (.s 24 78) (.n 26 (.s 13 13) (.n 47 (.s 47 47) (.s 21 26) (.g 5 47 5)) (.g 26 26 5))) (.g 5 24
  5))) (.s 21 21) (.g 5 42 5))) (.g 5 19 5))) (.s 16 21) (.g 5 37 5))) (.s 1 13) (.g 13 13 5)) (.n
  74 (.n 37 (.s 37 37) (.s 16 21) (.n 97 (.s 2 97) (.n 101 (.s 2 99) (.s 4 97) (.g 14 37 5)) (.g
  10 37 5))) (.s 4 74) (.g 10 14 5))) (.s 1 3) (.g 3 39 3))) (.s 21 78) (.g 10 39 5)) (.s 16 78)
  (.g 5 39 5))) (.n 3 (.n 14 (.s 2 12) (.n 13 (.n 18 (.n 30 (.s 3 27) (.s 14 16) (.n 35 (.s 8 27)
  (.s 14 21) tree12_104_7)) (.s 4 14) (.g 10 18 5)) (.s 1 13) (.g 13 13 5)) (.g 14 14 5)) (.s 1 3)
  (.g 3 25 5))

def tree12_104_9 : Tree :=
  .n 21 (.n 13 (.s 8 13) (.n 19 (.s 2 19) (.s 6 13) (.n 7 (.n 29 (.s 8 21) (.s 13 16) (.n 9 (.s 2
  7) (.s 4 9) (.n 17 (.n 14 (.s 7 7) (.s 1 13) (.n 12 (.n 24 (.s 7 17) (.s 11 13) (.n 20 (.s 8 12)
  (.s 4 16) (.n 60 (.n 68 (.s 8 60) (.n 64 (.n 69 (.n 79 (.n 90 (.s 21 69) (.n 100 (.s 21 79) (.n
  89 (.n 104 (.n 83 (.s 21 83) (.n 32 (.s 32 32) (.s 16 16) (.n 87 (.s 2 87) (.s 4 83) (.g 5 32
  5))) (.g 9 24 5)) (.s 4 100) (.g 5 9 9)) (.s 1 89) (.g 10 29 5)) (.g 5 5 9)) (.g 20 20 5)) (.s
  11 68) (.g 5 24 5)) (.s 1 68) (.g 5 14 5)) (.s 4 64) (.g 5 9 5)) (.g 9 9 5)) (.n 73 (.n 90 (.s
  17 73) (.n 94 (.s 21 73) (.s 4 90) (.g 15 29 5)) (.g 20 20 5)) (.s 13 60) (.g 9 14 5)) (.g 5 5
  5)))) (.s 1 11) (.g 12 14 5))) (.s 1 16) (.g 9 17 5)))) (.s 1 6) (.g 7 19 5))) (.g 13 13 5)) (.n
  82 (.n 80 (.s 2 80) (.n 74 (.s 8 74) (.s 6 74) (.n 12 (.n 14 (.s 2 12) (.n 13 (.n 84 (.s 2 82)
  (.s 4 80) (.n 7 (.n 17 (.n 19 (.s 2 17) (.n 20 (.s 7 13) (.s 1 19) (.n 90 (.s 8 82) (.n 94 (.s
  12 82) (.s 4 90) (.n 22 (.n 39 (.s 17 22) (.n 60 (.s 22 60) (.s 21 39) (.g 5 5 5)) (.g 5 39 5))
  (.s 1 21) (.g 22 22 5))) (.g 20 20 5))) (.g 5 19 5)) (.s 1 16) (.g 17 17 5)) (.s 1 6) (.g 7 7
  7))) (.s 1 13) (.g 13 13 5)) (.g 10 14 5)) (.s 1 11) (.g 12 12 5))) (.g 15 15 5)) (.n 3
  tree12_104_6 (.s 1 3) (.n 7 (.n 41 (.n 48 (.s 7 41) (.n 49 (.s 8 41) (.s 1 48) (.n 9 (.s 2 7)
  (.n 14 (.s 7 7) (.n 23 (.n 68 (.n 31 (.s 8 23) (.n 45 (.s 23 45) (.s 14 31) (.g 5 10 3)) (.g 15
  31 3)) (.s 14 68) (.g 3 15 5)) (.s 9 14) (.g 23 23 3)) (.g 5 14 3)) (.g 9 10 3))) (.g 3 15 3))
  (.s 41 41) (.g 5 41 3)) (.s 1 6) (.g 3 3 7))) (.n 7 (.n 17 (.n 22 (.n 27 (.n 25 (.s 2 25) (.s 4
  21) (.n 20 (.s 2 20) (.s 1 20) (.n 12 tree12_104_8 (.s 1 11) (.g 12 20 5)))) (.s 6 21) (.g 5 27
  5)) (.s 1 21) (.g 10 22 5)) (.s 1 16) (.g 15 17 5)) (.s 1 6) (.g 5 7 7))) (.g 5 21 5)

def tree12_104_10 : Tree :=
  .n 76 (.n 7 tree12_104_3 (.s 1 6) (.n 84 (.s 8 76) (.n 80 (.n 85 (.n 90 (.n 82 (.s 2 80) (.n 87
  (.s 2 85) (.n 78 (.s 2 76) (.s 4 78) (.n 14 (.s 14 76) (.n 18 (.n 70 (.n 62 (.s 8 62) (.n 88 (.s
  2 88) (.s 1 87) (.n 13 (.n 31 (.s 13 18) (.s 31 31) (.g 7 31 5)) (.s 1 13) (.g 5 13 7))) (.g 5 7
  5)) (.s 14 70) (.g 10 10 5)) (.s 4 14) (.g 10 18 5)) (.g 14 14 5))) (.g 7 10 7)) (.g 5 7 7)) (.s
  6 84) (.g 10 10 7)) (.s 1 84) (.g 5 10 7)) (.s 4 80) (.g 5 5 7)) (.g 7 7 7))) (.n 70 (.n 72 (.s
  2 70) (.s 4 72) (.n 12 (.n 82 (.s 12 70) (.s 6 76) (.n 7 (.n 16 (.s 8 8) (.n 17 tree12_104_4 (.s
  1 16) (.g 5 17 5)) (.g 16 16 5)) (.s 1 6) (.g 5 7 7))) (.s 6 6) (.g 10 12 5))) (.s 6 70) (.g 10
  10 5)) (.n 16 (.s 8 8) (.n 11 (.n 13 (.s 2 11) (.n 3 (.s 3 8) (.s 1 3) (.n 7 (.n 22 (.s 11 11)
  (.s 6 16) (.n 9 (.s 2 7) (.s 4 9) (.n 17 (.n 24 (.s 7 17) (.n 23 (.n 40 (.s 17 23) (.s 16 24)
  (.g 5 5 3)) (.s 1 23) (.g 23 23 3)) (.g 22 24 3)) (.s 1 16) (.g 9 17 5)))) (.s 1 6) (.g 3 3 7)))
  (.g 13 13 5)) (.n 15 (.n 13 (.s 2 13) (.n 7 (.s 7 8) (.s 1 6) (.n 3 (.n 19 (.n 21 (.s 2 19) (.n
  17 (.s 2 15) (.s 1 16) (.n 9 (.n 12 (.s 3 9) (.s 1 11) (.n 24 (.s 9 15) (.s 11 13) (.n 60 (.n 69
  (.s 9 60) (.n 79 (.s 19 60) (.n 65 (.n 80 (.s 15 65) (.s 1 79) (.g 5 5 7)) (.s 4 65) (.g 5 10
  5)) (.g 5 24 5)) (.g 7 12 5)) (.n 81 (.n 79 (.s 2 79) (.n 90 (.s 9 81) (.s 11 79) (.g 10 10 7))
  (.g 5 24 5)) (.s 21 60) (.g 7 24 5)) (.g 5 5 5)))) (.s 4 9) (.g 9 17 5))) (.g 5 21 5)) (.s 6 13)
  (.g 7 19 5)) (.s 1 3) (.g 3 3 7))) (.g 13 13 5)) (.s 1 15) tree12_104_9) (.n 15 (.n 7 (.s 7 8)
  (.s 1 6) (.n 60 (.n 62 (.s 2 60) (.n 68 (.s 8 60) (.s 6 62) (.g 7 11 5)) (.g 5 7 5)) (.n 64 (.n
  66 (.s 2 64) (.s 6 60) (.g 5 11 5)) (.s 4 60) (.g 7 7 5)) (.g 5 5 5))) (.s 1 15) (.g 11 15 5)))
  (.g 10 16 5))

def tree12_104_11 : Tree :=
  .n 80 (.n 9 (.s 9 71) (.n 72 (.s 8 72) (.n 13 (.n 73 (.s 2 71) (.s 1 72) (.n 18 (.n 31 (.s 13
  18) (.s 31 31) (.n 7 (.n 87 (.s 7 80) (.n 86 (.n 15 (.s 2 13) (.s 15 72) (.n 81 (.n 78 (.s 2 76)
  (.s 9 78) (.n 14 (.s 7 7) (.n 83 (.s 2 81) (.s 4 83) (.n 28 (.n 88 (.s 2 86) (.s 1 87) (.n 19
  (.s 19 61) (.n 33 (.s 28 33) (.s 14 19) (.g 5 33 5)) (.g 19 19 5))) (.s 14 14) (.g 5 28 5))) (.g
  14 14 5))) (.s 9 72) (.g 6 15 6))) (.s 1 86) (.g 5 31 5)) (.g 6 31 5)) (.n 11 (.s 2 11) (.s 4 7)
  (.n 82 (.s 2 80) (.n 75 (.n 14 (.s 14 61) (.s 7 7) (.n 69 (.s 2 69) (.s 7 62) (.g 5 14 5))) (.s
  7 75) (.g 5 10 6)) (.g 11 11 6))) (.g 6 7 5))) (.s 9 9) (.g 5 18 5))) (.s 4 9) (.g 5 13 5)) (.g
  6 6 6)) (.g 9 9 5)) (.n 79 (.s 3 76) (.s 1 79) (.n 84 (.s 8 76) (.s 4 80) (.n 18 (.n 9 (.s 9 9)
  (.n 13 (.n 89 (.s 13 76) (.s 9 80) (.n 33 (.s 33 33) (.n 24 (.n 29 (.n 34 (.n 12 (.s 12 12) (.n
  17 (.s 17 17) (.n 31 (.s 2 29) (.s 31 31) (.n 97 (.n 32 (.s 2 32) (.s 1 32) (.n 92 (.n 47 (.s 13
  34) (.s 33 47) (.n 95 (.s 2 95) (.s 33 62) (.n 40 (.n 101 (.s 40 61) (.n 102 (.n 74 (.s 2 74)
  (.s 12 62) (.n 100 (.s 2 100) (.s 1 100) (.n 45 (.n 20 (.s 2 18) (.n 60 (.n 30 (.s 30 30) (.n 15
  (.s 2 13) (.s 15 15) (.n 90 (.s 2 90) (.n 28 (.n 14 (.s 14 14) (.n 48 (.s 3 45) (.s 14 48) (.n
  104 (.s 2 102) (.s 14 90) (.g 6 48 5))) (.g 10 14 5)) (.s 28 62) (.g 6 28 5)) (.g 15 15 6))) (.g
  5 30 6)) (.s 20 60) (.g 5 5 5)) (.g 20 20 6)) (.s 12 33) (.g 5 45 5)))) (.s 1 101) (.g 5 47 5))
  (.g 10 31 6)) (.s 40 40) (.g 5 40 5)))) (.s 12 80) (.g 10 32 5))) (.s 17 80) (.g 6 31 6))) (.g
  17 17 5)) (.g 6 12 5)) (.s 1 33) (.g 5 34 5)) (.s 4 29) (.g 5 29 5)) (.s 9 24) (.g 5 24 5)) (.g
  6 33 5))) (.s 4 9) (.g 5 13 5)) (.g 9 9 5)) (.s 18 62) (.g 6 18 6)))) (.g 10 10 6)

def tree12_104_12 : Tree :=
  .n 71 (.n 5 (.s 5 71) (.s 1 4) (.n 3 (.n 62 (.n 9 (.s 9 62) (.n 60 (.s 2 60) (.n 70 (.s 8 62)
  (.n 13 (.n 61 (.n 75 (.s 13 62) (.n 69 (.s 2 69) (.s 1 69) (.n 14 (.s 14 62) (.n 74 (.s 2 74)
  (.s 1 74) (.n 18 (.n 80 (.s 18 62) (.n 79 (.s 3 76) (.s 1 79) (.n 23 (.n 15 (.s 2 13) (.s 1 14)
  (.n 81 (.n 85 (.s 23 62) (.n 19 (.s 19 62) (.n 84 (.s 3 81) (.s 1 84) (.n 28 (.n 90 (.s 28 62)
  (.n 89 (.s 8 81) (.s 1 89) (.n 33 (.s 28 33) (.s 14 19) (.g 6 33 5))) (.g 15 15 6)) (.s 9 19)
  (.g 6 28 5))) (.g 5 19 5)) (.g 10 15 6)) (.s 1 80) (.g 6 15 6))) (.s 9 14) (.g 6 23 5))) (.g 10
  10 6)) (.s 4 14) (.g 6 18 5))) (.g 5 14 5))) (.g 5 10 6)) (.s 1 60) (.g 5 6 5)) (.s 4 9) (.g 5
  13 5)) (.g 10 10 5)) (.g 5 5 5)) (.g 9 9 5)) (.n 61 (.n 66 (.n 63 (.s 2 61) (.s 1 62)
  tree12_104_11) (.s 4 62) (.g 6 10 5)) (.s 1 61) (.g 5 6 5)) (.g 6 6 5)) (.s 1 3) (.g 3 5 6)))
  (.n 72 (.n 80 (.s 8 72) (.n 70 (.s 2 70) (.s 1 70) (.n 5 (.n 84 (.s 8 76) (.s 4 80) (.n 7 (.s 2
  5) (.n 14 (.n 12 (.s 2 12) (.n 3 (.s 2 3) (.s 1 3) (.n 19 (.s 5 14) (.s 7 12) (.g 19 19 3))) (.g
  12 12 6)) (.s 7 7) (.g 10 14 6)) (.g 7 7 7))) (.s 1 4) (.g 10 10 5))) (.g 10 10 6)) (.s 1 71)
  (.g 6 6 6)) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 38 (.s 38 38) (.n 39 (.n 31 (.s 8 31) (.n 32 (.n
  34 (.s 2 32) (.s 4 34) (.n 7 (.s 2 5) (.s 7 31) (.g 7 34 3))) (.s 1 31) (.g 6 32 3)) (.g 10 31
  3)) (.s 1 38) (.g 3 6 3)) (.g 3 38 3))) (.s 1 4) (.g 5 6 6))

def tree12_104_13 : Tree :=
  .n 6 (.s 2 6) (.n 1 (.s 1 1) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 7 (.s 2 5) (.s 1 6) (.n 36 (.n 44
  (.s 8 36) (.n 40 (.n 76 (.s 36 40) (.n 80 (.s 40 40) (.s 4 76) (.g 3 7 7)) (.g 3 3 7)) (.s 4 40)
  (.g 3 7 3)) (.g 7 7 3)) (.n 40 (.n 80 (.s 40 40) (.n 44 (.n 84 (.s 40 44) (.s 4 80) (.g 7 7 7))
  (.s 36 44) (.g 7 7 3)) (.g 3 7 7)) (.s 4 36) (.g 3 7 3)) (.g 3 3 3)))) (.s 1 4) tree12_104_10)
  (.n 12 (.n 32 (.n 30 (.s 2 30) (.n 24 (.s 8 24) (.s 6 24) (.n 44 (.s 12 32) (.n 34 (.s 2 32) (.s
  4 30) (.n 14 (.s 2 12) (.s 14 30) (.g 10 14 1))) (.g 10 24 1))) (.g 10 10 1)) (.n 16 (.s 8 8)
  (.s 16 16) (.n 3 (.n 36 (.n 5 (.s 2 3) (.n 28 (.s 8 28) (.s 4 28) (.n 9 (.s 3 9) (.s 4 5) (.g 9
  9 1))) (.g 1 5 1)) (.s 4 32) (.g 10 16 1)) (.s 3 3) (.g 3 3 1))) (.n 3 (.n 11 (.s 3 8) (.n 5 (.s
  2 3) (.s 5 6) (.n 17 (.n 16 (.s 8 8) (.n 20 (.s 3 17) (.s 4 16) (.g 5 5 1)) (.g 1 5 1)) (.s 6
  11) (.g 5 17 1))) (.g 11 11 1)) (.s 3 3) (.g 1 1 3))) (.s 6 6) (.g 1 1 1))) (.n 76 (.n 68 (.s 8
  68) (.n 72 (.n 80 (.s 8 72) (.n 64 (.s 8 64) (.s 4 64) (.n 84 (.s 8 76) (.s 4 80) (.n 12 (.n 1
  (.s 1 1) (.n 14 (.s 2 12) (.n 7 (.n 18 (.n 5 (.s 2 5) (.s 1 4) (.n 70 (.s 2 70) (.n 71 (.n 15
  (.s 7 8) (.s 1 14) (.n 81 (.n 90 (.s 18 72) (.n 69 (.s 2 69) (.s 1 68) (.n 13 (.n 85 (.s 13 72)
  (.n 17 (.n 94 (.s 13 81) (.s 4 90) (.n 34 (.s 17 17) (.s 34 34) (.g 10 34 5))) (.s 17 68) (.g 17
  17 5)) (.g 10 15 6)) (.s 1 13) (.g 6 13 5))) (.g 15 15 6)) (.s 1 80) (.g 6 15 6))) (.s 1 70) (.g
  5 6 6)) (.g 10 10 5))) (.s 4 14) (.g 6 18 6)) (.s 7 7) (.g 7 7 7)) (.g 10 14 6)) (.g 10 64 1))
  (.s 12 68) (.g 12 12 6)))) (.g 10 10 6)) (.s 4 68) (.g 6 6 6)) (.n 1 (.s 1 1) tree12_104_12 (.n
  84 (.s 8 76) (.n 80 (.n 88 (.s 8 80) (.s 4 84) (.g 10 68 1)) (.s 4 80) (.g 10 10 6)) (.g 6 68
  1)))) (.n 72 (.n 80 (.s 8 72) (.s 4 76) (.g 10 10 6)) (.s 4 72) (.g 6 6 6)) (.g 6 10 6))

def tree12_104_14 : Tree :=
  .n 41 (.n 36 (.s 5 36) (.n 46 (.s 5 41) (.n 10 (.s 5 5) (.s 10 36) (.n 50 (.n 43 (.s 2 41) (.n
  48 (.s 2 48) (.n 91 (.s 41 50) (.s 43 48) (.g 3 8 8)) (.g 8 10 3)) (.g 3 10 3)) (.s 4 46) (.g 10
  10 3))) (.g 8 8 3)) (.g 3 3 3)) (.n 48 (.n 46 (.s 2 46) (.n 96 (.s 48 48) (.n 50 (.s 2 48) (.s 4
  46) (.n 10 (.s 5 5) (.n 36 (.n 86 (.n 12 (.s 12 36) (.n 88 (.s 2 86) (.n 24 (.s 24 24) (.s 12
  12) (.n 34 (.s 2 34) (.s 12 34) (.n 98 (.n 72 (.s 36 36) (.n 62 (.s 36 62) (.s 10 62) (.g 8 24
  3)) (.g 8 34 3)) (.s 10 88) (.g 34 34 3)))) (.g 8 50 3)) (.g 8 12 3)) (.s 10 86) (.g 3 3 8)) (.s
  10 36) (.g 3 3 3)) (.g 10 10 3))) (.g 8 8 8)) (.g 8 8 3)) (.n 7 (.s 2 5) (.s 7 41) (.n 40 (.n 45
  (.s 5 40) (.s 4 41) (.g 7 8 3)) (.s 1 40) (.g 3 7 3))) (.n 10 (.s 5 5) (.n 9 (.n 11 (.s 2 9) (.s
  1 10) (.n 7 (.s 2 5) (.n 14 (.s 5 9) (.s 4 10) (.n 46 (.n 92 (.s 46 46) (.n 96 (.n 91 (.s 5 91)
  (.s 1 91) (.g 3 8 8)) (.s 4 92) (.g 8 8 8)) (.g 14 48 3)) (.n 36 (.n 92 (.n 97 (.s 5 92) (.n 96
  (.n 34 (.s 2 34) (.s 7 34) (.n 98 (.s 2 96) (.s 1 97) (.g 34 34 3))) (.s 1 96) (.g 8 8 8)) (.g 3
  14 8)) (.s 46 46) (.g 14 48 3)) (.s 10 36) (.g 3 3 3)) (.g 8 8 3))) (.g 7 11 3))) (.s 1 9) (.g 9
  9 3)) (.g 8 10 3))) (.g 3 8 3)

def tree12_104_15 : Tree :=
  .n 92 (.n 90 (.s 2 90) (.n 94 (.s 2 92) (.s 4 90) (.n 11 (.n 9 (.s 2 9) (.n 22 (.s 11 11) (.n 13
  (.s 2 11) (.s 4 9) (.n 81 (.s 11 81) (.s 9 81) (.n 18 (.n 23 (.n 26 (.n 7 (.s 7 11) (.n 6 (.n 98
  (.s 6 92) (.n 76 (.n 99 (.s 23 76) (.s 1 98) (.n 44 (.s 18 26) (.s 22 22) (.g 5 44 5))) (.s 22
  76) (.g 13 13 5)) (.g 5 13 8)) (.s 1 6) (.g 8 13 6)) (.g 7 7 8)) (.s 4 22) (.g 5 26 5)) (.s 1
  22) (.g 8 23 5)) (.s 4 18) (.g 13 18 5)))) (.g 22 22 5)) (.g 5 9 8)) (.n 7 (.n 22 (.n 9 (.s 2 7)
  (.n 15 (.s 7 15) (.s 4 11) (.n 29 (.s 7 22) (.n 70 (.s 22 70) (.n 66 (.n 73 (.s 7 66) (.n 20 (.s
  2 20) (.s 9 11) (.n 85 (.s 7 85) (.n 96 (.n 103 (.s 7 96) (.n 99 (.s 7 92) (.s 4 99) (.n 44 (.s
  22 22) (.s 29 44) (.g 5 44 5))) (.g 8 15 8)) (.s 11 85) (.g 8 8 8)) (.g 15 20 5))) (.g 8 15 5))
  (.s 4 66) (.g 8 8 5)) (.g 5 15 5)) (.g 15 29 5))) (.g 5 9 8)) (.s 11 11) (.g 22 22 5)) (.s 4 7)
  (.g 7 7 8)) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 96 (.n 9 (.s 2 7) (.n 99 (.s 3 96) (.s 9 90) (.g 8 11
  8)) (.g 5 9 8)) (.s 6 90) (.g 5 11 8)) (.s 1 6) (.g 7 7 8)) (.g 6 8 8)) (.s 1 3) (.g 3 11 8))))
  (.g 5 5 8)) (.n 93 (.n 96 (.n 91 (.s 2 91) (.s 1 91) (.n 3 (.s 3 93) (.s 1 3) (.g 3 8 8))) (.s 4
  92) (.g 8 8 8)) (.s 1 92) (.g 5 8 8)) (.n 36 (.n 34 (.s 2 34) (.n 38 (.s 2 36) (.s 4 34) (.n 3
  (.n 6 (.s 3 3) (.n 7 (.n 33 (.s 3 33) (.s 1 33) (.n 9 (.s 2 7) (.n 10 (.s 3 7) (.s 1 9) (.n 68
  (.n 32 (.s 32 36) (.n 66 (.s 2 66) (.s 32 34) (.g 8 8 5)) (.g 10 32 5)) (.s 34 34) (.g 8 10 5)))
  (.g 9 33 5))) (.s 1 6) (.g 5 7 8)) (.g 6 6 8)) (.s 1 3) (.g 3 5 3))) (.g 8 34 5)) (.n 37 (.n 35
  (.s 2 35) (.s 1 35) (.n 3 (.n 6 (.s 3 3) (.n 34 (.s 3 34) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 68
  (.n 70 (.s 2 68) (.s 34 36) (.g 10 10 5)) (.s 34 34) (.g 8 10 5))) (.s 1 6) (.g 7 35 5)) (.g 8
  34 5)) (.g 6 6 8)) (.s 1 3) (.n 40 (.n 39 (.s 2 37) (.n 38 (.s 2 38) (.s 1 38) (.g 3 5 3)) (.g 3
  39 5)) (.s 4 36) (.g 5 5 3)))) (.s 1 36) (.g 5 37 5)) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 10 (.s 3 7)
  (.s 4 6) (.n 34 (.n 32 (.s 2 32) (.n 68 (.s 34 34) (.n 100 (.n 66 (.s 34 66) (.n 98 (.s 2 98)
  (.s 32 66) (.g 8 10 8)) (.g 8 8 5)) (.s 32 68) (.g 10 10 8)) (.g 8 10 5)) (.g 10 32 5)) (.n 68
  (.n 65 (.s 3 65) (.n 66 (.s 2 66) (.s 1 65) (.g 8 8 5)) (.g 5 10 5)) (.s 34 34) (.g 8 10 5)) (.g
  8 34 5))) (.s 1 6) (.g 5 7 8)) (.g 6 36 5)) (.s 1 3) (.g 3 3 3)))

def tree12_104_16 : Tree :=
  .n 26 (.n 6 (.n 12 (.s 6 6) (.n 24 (.s 2 24) (.s 12 12) (.n 13 (.s 13 13) (.n 3 (.s 3 3) (.n 7
  (.n 19 (.s 7 19) (.n 9 (.s 2 7) (.s 3 9) (.n 5 (.s 2 5) (.n 28 (.s 2 26) (.n 32 (.s 6 26) (.s 4
  28) (.n 14 (.s 7 7) (.s 5 14) (.g 8 14 1))) (.g 9 9 1)) (.g 5 9 1))) (.g 1 8 1)) (.s 3 4) (.g 7
  7 1)) (.n 16 (.n 32 (.s 6 26) (.n 14 (.s 2 14) (.n 19 (.n 7 (.s 7 19) (.s 7 7) (.g 7 7 1)) (.s
  13 19) (.g 1 8 1)) (.g 1 3 1)) (.g 1 1 3)) (.s 4 12) (.g 3 3 1))) (.g 1 13 1))) (.g 1 1 1)) (.n
  12 (.n 10 (.s 2 10) (.s 4 6) (.n 28 (.s 2 26) (.n 14 (.s 2 12) (.s 14 14) (.n 32 (.n 34 (.s 2
  32) (.s 6 28) (.g 10 14 1)) (.s 4 28) (.g 8 14 1))) (.g 8 10 1))) (.s 6 6) (.g 1 1 1)) (.n 24
  (.s 2 24) (.n 12 (.n 28 (.s 2 26) (.s 4 24) (.n 10 (.s 2 10) (.n 14 (.s 2 12) (.s 4 10) (.n 52
  (.s 26 26) (.n 76 (.n 74 (.s 2 74) (.n 88 (.s 12 76) (.n 22 (.n 44 (.s 22 22) (.s 44 44) (.g 6
  28 1)) (.s 22 52) (.g 6 6 1)) (.g 14 14 6)) (.g 6 8 6)) (.s 24 52) (.g 8 8 6)) (.g 14 28 1)))
  (.g 8 10 1))) (.s 12 12) (.g 1 1 1)) (.g 6 8 1))) (.n 6 (.n 12 (.s 6 6) (.n 7 (.n 13 (.s 6 7)
  (.s 13 13) (.n 24 (.n 31 (.s 7 24) (.n 19 (.n 14 (.s 7 7) (.s 12 14) (.n 38 (.s 19 19) (.s 12
  26) (.g 14 14 1))) (.s 12 19) (.g 1 8 1)) (.g 8 13 1)) (.s 12 12) (.g 1 13 1))) (.n 3 (.s 3 3)
  (.s 3 4) (.n 14 (.n 16 (.s 2 14) (.s 4 12) (.g 3 3 1)) (.s 7 7) (.g 1 3 1))) (.n 24 (.n 30 (.s 6
  24) (.s 4 26) (.n 48 (.s 24 24) (.n 96 (.n 72 (.s 24 72) (.n 94 (.s 2 94) (.n 84 (.n 82 (.s 2
  82) (.s 12 82) (.g 1 1 8)) (.s 12 72) (.g 7 7 7)) (.g 7 7 8)) (.g 1 1 7)) (.s 48 48) (.g 8 8 8))
  (.g 8 30 1))) (.s 12 12) (.g 7 7 1))) (.g 1 1 1)) (.n 12 (.n 10 (.s 2 10) (.s 4 6) (.n 30 (.n 28
  (.s 2 28) (.n 32 (.s 2 30) (.s 4 28) (.n 14 (.s 2 12) (.s 14 14) (.g 8 14 1))) (.g 8 10 1)) (.s
  4 26) (.g 10 10 1))) (.s 6 6) (.g 1 1 1)) (.n 22 (.n 24 (.s 2 22) (.n 12 (.n 20 (.s 2 20) (.s 4
  20) (.n 50 (.n 38 (.s 12 38) (.n 62 (.s 12 50) (.s 24 38) (.g 1 1 6)) (.g 8 20 1)) (.s 24 26)
  (.g 20 20 1))) (.s 12 12) (.g 1 1 1)) (.g 6 8 1)) (.s 4 22) (.g 6 6 1))) (.g 8 8 1)

def tree12_104_17 : Tree :=
  .n 8 (.n 6 (.s 2 6) (.s 3 3) (.n 7 (.s 2 5) (.n 50 (.s 2 48) (.n 10 (.s 2 8) (.s 3 7) (.n 56 (.s
  8 48) (.n 43 (.s 5 43) (.s 7 43) (.n 17 (.n 9 (.s 8 9) (.n 25 (.s 8 17) (.s 25 25) (.n 12 (.s 5
  12) (.s 3 9) (.n 65 (.s 17 48) (.s 9 56) (.n 13 (.s 5 8) (.n 15 (.s 2 15) (.n 69 (.n 71 (.s 2
  69) (.s 15 56) (.g 6 25 4)) (.s 13 56) (.g 4 25 4)) (.g 10 15 4)) (.g 12 13 4))))) (.g 4 9 4))
  (.n 16 (.s 8 8) (.s 1 16) (.n 24 (.s 24 24) (.s 7 17) (.n 100 (.n 92 (.s 8 92) (.n 89 (.n 93 (.n
  87 (.s 2 87) (.n 88 (.s 5 88) (.s 1 87) (.g 24 24 4)) (.g 4 43 4)) (.s 1 92) (.g 10 43 4)) (.s 3
  89) (.g 6 43 4)) (.g 16 16 6)) (.s 50 50) (.g 16 24 6)))) (.n 63 (.n 61 (.s 2 61) (.n 68 (.s 5
  63) (.s 7 61) (.g 4 4 6)) (.g 4 17 4)) (.s 7 56) (.g 6 17 4)))) (.g 6 10 4))) (.g 4 6 4)) (.g 6
  7 4))) (.n 9 (.n 7 (.s 2 5) (.s 1 7) (.n 6 (.n 54 (.s 6 48) (.n 51 (.n 11 (.s 2 9) (.s 3 8) (.n
  55 (.n 46 (.s 2 46) (.s 8 46) (.n 57 (.s 2 55) (.s 3 54) (.n 10 (.s 5 5) (.n 13 (.n 18 (.s 5 13)
  (.s 8 10) (.n 99 (.s 48 51) (.n 100 (.n 95 (.s 5 95) (.n 85 (.n 92 (.n 76 (.s 9 76) (.n 90 (.s 2
  90) (.n 84 (.n 93 (.s 9 84) (.s 3 90) (.g 7 46 4)) (.s 8 76) (.g 7 7 7)) (.g 4 46 4)) (.g 18 18
  4)) (.s 3 92) (.g 4 18 7)) (.s 10 85) (.g 4 11 7)) (.g 7 18 7)) (.s 1 99) (.g 7 53 4)) (.g 11 18
  7))) (.s 3 10) (.g 4 13 4)) (.g 7 10 4)))) (.s 1 54) (.g 4 11 4))) (.s 3 51) (.g 4 7 4)) (.g 7 7
  4)) (.s 3 3) (.g 6 7 4))) (.s 1 8) (.g 4 9 4)) (.n 96 (.s 48 48) (.n 97 (.n 95 (.s 2 95) (.s 1
  95) (.n 7 (.s 2 5) (.n 99 (.s 2 97) (.s 3 96) (.n 6 (.n 11 (.s 5 6) (.n 10 (.s 5 5) (.s 1 10)
  (.n 103 (.s 6 97) (.s 7 96) (.g 10 53 4))) (.g 4 11 8)) (.s 1 6) (.g 6 53 4))) (.g 7 8 8))) (.s
  1 96) (.g 4 53 4)) (.g 8 8 8))

def tree12_104_18 : Tree :=
  .n 41 (.n 43 (.s 2 41) (.s 3 43) (.n 91 (.n 51 (.s 41 51) (.s 5 46) (.n 99 (.n 7 (.s 7 41) (.n
  87 (.n 89 (.s 2 87) (.s 5 89) (.n 93 (.s 2 91) (.s 1 93) (.n 10 (.n 101 (.s 2 99) (.s 3 98) (.n
  11 (.s 11 41) (.n 18 (.n 57 (.n 9 (.s 9 9) (.n 12 (.s 2 10) (.s 1 11) (.n 37 (.n 39 (.s 2 37)
  (.s 7 39) (.n 22 (.n 35 (.s 2 35) (.s 11 35) (.n 26 (.s 22 26) (.n 79 (.s 22 57) (.n 17 (.n 88
  (.n 23 (.s 6 17) (.s 3 23) (.n 86 (.s 2 86) (.s 7 79) (.g 23 23 4))) (.s 9 79) (.g 4 4 8)) (.s 9
  17) (.g 4 17 8)) (.g 4 35 4)) (.g 26 35 4))) (.s 11 11) (.g 22 39 4))) (.s 9 37) (.g 12 37 4)))
  (.g 4 9 8)) (.s 11 46) (.g 4 57 4)) (.s 7 11) (.g 18 43 4)) (.g 11 50 4))) (.s 3 7) (.g 10 43
  4)))) (.s 7 87) (.g 4 43 4)) (.g 4 7 4)) (.s 1 98) (.g 8 51 4))) (.s 3 91) (.g 8 43 4))) (.s 5
  41) (.n 89 (.n 91 (.s 2 89) (.s 3 91) (.n 10 (.n 43 (.n 47 (.n 95 (.s 6 89) (.s 1 94) (.n 99 (.s
  10 89) (.s 1 98) (.n 9 (.s 9 43) (.n 14 (.n 7 (.s 7 7) (.n 49 (.s 2 47) (.s 3 46) (.n 97 (.n 103
  (.s 6 97) (.s 5 98) (.n 12 (.s 2 10) (.s 3 9) (.n 39 (.n 13 (.s 13 39) (.n 22 (.n 37 (.s 2 37)
  (.s 9 37) (.n 26 (.s 22 26) (.s 13 13) (.g 26 37 4))) (.s 9 13) (.g 22 41 4)) (.g 13 50 4)) (.s
  7 39) (.g 12 39 4)))) (.s 1 96) (.g 8 49 4))) (.g 4 7 8)) (.s 5 9) (.g 14 41 4)) (.g 9 50 4))))
  (.s 1 46) (.g 4 47 4)) (.s 3 43) (.g 8 43 4)) (.s 5 5) (.g 10 41 4))) (.s 5 89) (.g 8 41 4))

def tree12_104_19 : Tree :=
  .n 43 (.n 90 (.s 43 47) (.n 91 (.s 43 48) (.s 1 90) (.n 45 (.s 2 43) (.s 45 45) (.n 10 (.n 89
  (.n 93 (.n 99 (.s 6 93) (.s 3 96) (.n 15 (.n 9 (.s 6 9) (.n 13 (.s 2 13) (.n 12 (.s 2 10) (.s 1
  12) (.n 97 (.n 104 (.s 15 89) (.n 52 (.n 103 (.s 6 97) (.s 1 103) (.n 18 (.n 17 (.s 2 15) (.n 26
  (.s 26 26) (.s 9 17) (.n 33 (.s 10 33) (.n 37 (.s 6 37) (.n 70 (.s 18 52) (.s 33 37) (.g 4 26
  4)) (.g 26 37 4)) (.g 26 33 4))) (.g 17 46 4)) (.s 5 13) (.g 18 45 4))) (.s 52 52) (.g 4 8 4))
  (.g 12 12 8)) (.s 1 96) (.g 12 45 4))) (.g 13 46 4)) (.g 9 46 4)) (.n 14 (.n 7 (.s 7 7) (.n 16
  (.s 2 14) (.s 1 15) (.n 101 (.n 103 (.s 2 101) (.s 7 96) (.n 18 (.n 30 (.s 18 30) (.s 15 15) (.n
  25 (.s 18 25) (.n 33 (.s 10 33) (.n 66 (.s 18 48) (.s 33 33) (.n 22 (.n 26 (.s 22 26) (.s 1 25)
  (.n 37 (.s 6 37) (.n 70 (.s 22 48) (.s 33 37) (.g 4 26 4)) (.g 26 37 4))) (.s 3 22) (.g 4 22
  4))) (.g 30 33 4)) (.g 25 30 4))) (.s 3 15) (.g 18 45 4))) (.s 5 96) (.g 16 45 4))) (.g 4 7 8))
  (.s 1 14) (.g 14 45 4)) (.g 4 15 8))) (.s 1 93) (.g 8 45 4)) (.s 1 89) (.g 4 45 4)) (.s 5 5) (.g
  10 45 4)))) (.g 4 46 4)) (.n 51 (.n 42 (.s 6 42) (.s 1 42) (.n 86 (.n 88 (.s 2 86) (.n 92 (.s 6
  86) (.n 53 (.s 2 51) (.s 43 53) (.n 97 (.n 101 (.n 11 (.s 11 86) (.n 99 (.s 2 97) (.s 3 96) (.n
  15 (.s 15 86) (.n 38 (.s 38 48) (.s 5 38) (.n 45 (.s 2 45) (.s 43 45) (.n 10 (.n 14 (.n 89 (.n
  91 (.s 2 89) (.s 1 91) (.n 12 (.s 2 10) (.s 1 11) (.n 39 (.s 39 47) (.n 55 (.n 82 (.n 54 (.s 6
  48) (.s 11 43) (.n 102 (.s 47 55) (.n 103 (.s 2 101) (.s 1 102) (.n 18 (.n 64 (.s 18 64) (.n 25
  (.n 16 (.s 2 14) (.s 1 15) (.n 35 (.s 10 25) (.n 34 (.s 14 34) (.s 1 34) (.n 29 (.s 18 29) (.s
  29 35) (.g 29 34 4))) (.g 16 35 4))) (.s 25 39) (.g 25 38 4)) (.g 12 12 4)) (.s 3 15) (.g 18 45
  4))) (.g 8 54 4))) (.s 39 43) (.g 4 38 4)) (.s 39 55) (.g 4 55 4)) (.g 12 39 4)))) (.s 1 88) (.g
  4 45 4)) (.s 1 14) (.g 14 45 4)) (.s 1 10) (.g 10 45 4)))) (.g 4 15 8))) (.g 4 11 8)) (.s 5 96)
  (.g 8 53 4)) (.s 1 96) (.g 4 53 4))) (.g 4 8 8)) (.g 4 4 8)) (.s 43 43) (.g 4 42 4))) (.s 43 51)
  (.g 4 51 4)) (.n 12 (.s 6 6) (.n 7 (.n 9 (.s 2 7) (.s 3 9) (.g 9 46 4)) (.s 5 7) (.g 7 8 8)) (.g
  12 43 4))

def tree12_104_20 : Tree :=
  .n 43 (.n 86 (.s 43 43) (.n 41 (.s 2 41) (.s 41 47) (.n 85 (.n 89 (.n 45 (.s 2 43) (.s 45 47)
  (.n 93 (.n 49 (.s 6 43) (.s 47 49) (.n 97 (.n 91 (.s 2 89) (.s 1 91) (.n 10 (.n 9 (.s 9 43) (.n
  56 (.n 95 (.s 2 93) (.s 1 95) (.n 13 (.s 13 43) (.n 83 (.s 2 83) (.s 3 83) (.n 39 (.n 99 (.s 2
  97) (.s 3 96) (.n 55 (.s 39 55) (.n 12 (.s 2 10) (.s 1 12) (.n 31 (.n 38 (.s 10 38) (.s 9 38)
  (.n 21 (.s 10 21) (.n 26 (.s 26 26) (.s 5 21) (.n 33 (.s 2 31) (.s 33 55) (.g 26 33 4))) (.g 21
  38 4))) (.s 31 55) (.g 12 31 4))) (.g 4 55 4))) (.s 39 47) (.g 4 39 4))) (.g 13 42 4))) (.s 9
  47) (.g 8 8 4)) (.g 9 42 4)) (.s 5 5) (.g 10 41 4))) (.s 1 96) (.g 8 49 4))) (.s 1 92) (.g 8 45
  4))) (.s 1 88) (.g 8 41 4)) (.s 1 85) (.g 4 41 4))) (.g 4 42 4)) (.n 86 (.n 90 (.n 38 (.s 38 48)
  (.s 5 38) (.n 45 (.s 45 45) (.s 43 45) (.n 89 (.n 93 (.n 41 (.s 41 48) (.s 41 47) (.n 85 (.n 87
  (.s 2 85) (.s 1 87) (.n 9 (.s 9 85) (.n 56 (.n 91 (.s 2 89) (.s 1 91) (.n 10 (.n 95 (.s 2 93)
  (.s 1 95) (.n 14 (.n 99 (.s 6 93) (.s 3 96) (.n 18 (.n 12 (.s 2 10) (.s 3 9) (.n 97 (.n 100 (.s
  6 94) (.n 11 (.s 11 86) (.n 34 (.s 14 34) (.s 9 34) (.n 79 (.s 6 79) (.s 9 79) (.n 16 (.s 2 14)
  (.s 5 11) (.n 101 (.n 68 (.s 18 68) (.n 21 (.n 25 (.n 23 (.s 2 21) (.n 31 (.s 6 25) (.n 60 (.s
  25 60) (.n 78 (.n 13 (.n 102 (.s 13 89) (.n 103 (.s 2 101) (.s 1 102) (.n 22 (.s 22 56) (.s 1
  22) (.g 22 41 4))) (.g 12 50 4)) (.s 13 47) (.g 13 34 4)) (.s 31 47) (.g 4 34 4)) (.g 4 16 4))
  (.g 8 31 4)) (.g 16 23 4)) (.s 25 43) (.g 25 34 4)) (.s 21 47) (.g 21 34 4)) (.g 12 16 4)) (.s 1
  100) (.g 16 45 4))))) (.g 4 11 8)) (.g 8 12 8)) (.s 1 96) (.g 12 45 4))) (.s 9 9) (.g 18 41 4)))
  (.s 5 9) (.g 14 41 4))) (.s 1 9) (.g 10 41 4))) (.s 9 47) (.g 8 8 4)) (.g 9 38 4))) (.s 3 85)
  (.g 4 41 4))) (.s 1 92) (.g 8 45 4)) (.s 1 88) (.g 4 45 4)))) (.s 43 47) (.g 4 46 4)) (.s 43 43)
  (.g 4 42 4)) (.n 87 (.n 91 (.n 89 (.s 2 87) (.s 1 88) (.n 45 (.n 93 (.s 2 91) (.s 1 92) (.n 49
  (.s 45 49) (.s 47 49) (.g 4 49 4))) (.s 45 47) (.g 4 45 4))) (.s 1 91) (.g 8 43 4)) (.s 1 87)
  (.g 4 43 4))

def tree12_104_21 : Tree :=
  .n 19 (.n 13 (.s 6 13) (.n 17 (.s 2 17) (.n 14 (.n 7 (.s 7 7) (.n 12 (.s 2 10) (.s 1 12) (.n 99
  (.n 16 (.s 2 14) (.s 1 16) (.n 103 (.n 72 (.s 19 72) (.n 20 (.s 6 14) (.s 3 17) (.n 80 (.s 19
  80) (.n 24 (.s 10 14) (.s 7 17) (.n 29 (.s 10 19) (.n 84 (.s 19 84) (.n 81 (.s 10 81) (.s 1 80)
  (.n 43 (.s 43 48) (.s 29 43) (.n 18 (.n 87 (.n 37 (.s 18 19) (.n 68 (.s 19 68) (.n 30 (.s 18 30)
  (.s 1 29) (.n 31 (.n 74 (.n 49 (.s 18 31) (.n 56 (.s 18 56) (.s 7 49) (.g 4 12 4)) (.g 4 49 4))
  (.s 37 37) (.g 4 30 4)) (.s 31 37) (.g 30 31 4))) (.g 4 24 4)) (.g 4 37 4)) (.s 3 84) (.g 4 43
  4)) (.s 1 17) (.g 18 43 4)))) (.g 20 24 4)) (.g 24 29 4))) (.g 20 20 4))) (.g 16 16 4)) (.s 7
  96) (.g 16 47 4))) (.s 3 96) (.g 12 47 4))) (.g 7 46 4)) (.s 1 13) (.g 14 47 4)) (.g 4 17 8))
  (.g 4 13 8)) (.n 14 (.n 7 (.s 7 7) (.n 16 (.s 2 14) (.s 3 16) (.n 103 (.n 20 (.s 6 14) (.s 1 19)
  (.n 24 (.s 10 14) (.s 5 19) (.n 77 (.s 14 77) (.s 19 77) (.n 12 (.s 2 10) (.s 5 7) (.n 39 (.n 33
  (.s 6 33) (.n 52 (.s 39 52) (.s 19 33) (.g 4 8 4)) (.g 4 33 4)) (.n 34 (.s 14 34) (.s 5 34) (.n
  78 (.n 25 (.s 25 78) (.n 64 (.s 14 64) (.s 25 39) (.g 4 20 4)) (.g 12 25 4)) (.s 39 39) (.g 4 34
  4))) (.n 22 (.n 26 (.s 22 26) (.s 7 19) (.n 70 (.s 22 48) (.n 35 (.n 13 (.s 13 22) (.n 57 (.s 22
  35) (.s 13 57) (.g 4 57 4)) (.g 13 24 4)) (.s 35 35) (.g 26 35 4)) (.g 4 26 4))) (.s 3 19) (.g
  22 39 4))))))) (.s 7 96) (.g 16 47 4))) (.g 7 46 4)) (.s 5 14) (.g 14 47 4)) (.n 38 (.s 10 38)
  (.n 42 (.s 6 42) (.n 45 (.n 90 (.s 45 45) (.n 52 (.n 7 (.s 7 45) (.n 14 (.n 49 (.n 34 (.s 14 34)
  (.n 63 (.s 14 49) (.n 17 (.n 15 (.s 2 15) (.n 78 (.s 17 78) (.s 15 63) (.g 19 19 4)) (.g 15 46
  4)) (.s 17 17) (.g 4 17 8)) (.g 4 19 4)) (.g 19 34 4)) (.s 7 42) (.g 4 49 4)) (.s 7 7) (.g 14 47
  4)) (.g 7 46 4)) (.s 38 52) (.g 4 8 4)) (.g 4 46 4)) (.s 3 42) (.g 8 45 4)) (.g 19 42 4)) (.g 19
  38 4))

def tree12_104_22 : Tree :=
  .n 20 (.n 68 (.s 20 48) (.n 10 (.s 10 10) (.s 5 5) (.n 18 (.s 2 18) (.s 18 50) (.n 96 (.s 48 48)
  (.n 28 (.s 20 28) (.s 28 68) (.n 46 (.s 2 46) (.s 46 50) (.n 8 (.n 56 (.s 8 48) (.n 12 (.s 8 12)
  (.s 12 56) (.n 100 (.n 52 (.s 48 52) (.n 16 (.s 8 8) (.s 16 52) (.n 102 (.s 2 100) (.s 50 52)
  (.g 16 46 4))) (.g 6 6 4)) (.s 50 50) (.g 12 28 6))) (.g 6 10 4)) (.n 76 (.n 88 (.n 78 (.s 2 76)
  (.n 86 (.s 2 86) (.s 8 78) (.g 18 28 4)) (.g 10 28 4)) (.s 8 88) (.g 10 18 6)) (.s 8 68) (.g 18
  18 4)) (.n 100 (.n 52 (.s 48 52) (.n 102 (.s 2 100) (.s 50 52) (.g 4 18 8)) (.g 4 8 4)) (.s 50
  50) (.g 10 10 8))))) (.g 18 18 6)))) (.g 4 4 6)) (.n 70 (.n 68 (.s 2 68) (.n 72 (.s 2 70) (.n 52
  (.n 22 (.s 22 48) (.s 22 50) (.n 88 (.n 86 (.s 2 86) (.n 66 (.n 18 (.s 18 48) (.s 18 50) (.n 100
  (.s 48 52) (.s 50 50) (.g 18 22 6))) (.s 20 66) (.g 4 22 4)) (.g 4 22 6)) (.s 20 68) (.g 6 22
  6))) (.s 20 52) (.g 6 6 4)) (.g 6 6 6)) (.g 4 4 6)) (.s 20 50) (.g 4 6 6)) (.n 100 (.n 52 (.s 48
  52) (.n 102 (.s 2 100) (.s 50 52) (.n 11 (.n 9 (.s 2 9) (.n 22 (.s 11 11) (.n 31 (.n 72 (.n 42
  (.s 11 31) (.n 36 (.s 36 36) (.n 84 (.n 86 (.s 2 84) (.s 36 50) (.g 6 20 6)) (.s 42 42) (.g 4 20
  6)) (.g 6 36 6)) (.g 20 42 4)) (.s 22 50) (.g 6 6 6)) (.s 9 22) (.g 31 31 4)) (.g 20 22 6)) (.g
  6 6 9)) (.n 22 (.n 26 (.s 22 26) (.s 26 26) (.n 16 (.n 38 (.s 16 22) (.n 84 (.s 16 84) (.n 90
  (.n 42 (.s 42 48) (.s 42 42) (.g 20 42 4)) (.s 38 52) (.g 4 26 6)) (.g 4 20 6)) (.g 4 38 6)) (.s
  5 11) (.g 16 26 6))) (.s 11 11) (.g 20 22 6)) (.n 55 (.n 57 (.s 2 55) (.s 5 52) (.g 6 11 4)) (.s
  5 50) (.g 4 11 4)))) (.g 6 6 4)) (.s 50 50) (.g 20 20 6))

def tree12_104_23 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.n 53 (.s 5 48) (.n 50 (.s 2 48) (.s 3 50) (.n 6 (.n 54 (.s 6 48) (.s 1 53)
  (.n 7 (.s 2 5) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 4)) (.g 7 7 4))) (.s 3 3) (.g 4 6 4)))
  tree12_104_17) (.n 46 (.s 2 46) (.n 47 (.n 45 (.s 2 45) (.s 1 45) (.n 6 (.n 11 (.s 5 6) (.n 12
  (.s 6 6) (.s 1 11) (.g 3 12 3)) (.g 4 11 3)) (.n 7 (.s 2 5) (.s 1 6) (.n 92 (.n 50 (.s 2 48) (.n
  44 (.s 44 48) (.s 6 44) (.g 7 7 3)) (.g 3 7 4)) (.s 46 46) (.g 7 45 4))) (.n 49 (.s 2 47) (.n 50
  (.s 2 48) (.s 1 49) (.g 4 6 4)) (.g 3 6 4)))) (.s 1 46) (.g 3 4 4)) (.g 3 3 4))) (.n 6 (.n 3 (.s
  3 3) (.n 8 (.s 2 6) (.s 3 5) (.n 96 (.s 48 48) (.n 46 (.s 2 46) (.n 92 (.n 50 (.s 2 48) (.s 46
  50) (.n 94 (.s 2 92) (.n 98 (.s 6 92) (.n 52 tree12_104_18 (.s 46 52) (.g 4 8 4)) (.g 8 50 4))
  (.g 4 50 4))) (.s 46 46) (.g 4 8 8)) (.n 47 (.n 94 (.s 47 47) (.n 95 (.s 47 48) (.s 1 94)
  tree12_104_19) (.g 8 46 4)) (.n 52 (.n 94 (.n 88 (.s 6 88) (.n 92 (.s 2 92) (.n 42 (.s 6 42) (.s
  5 42) (.n 50 (.s 2 48) (.s 3 47) tree12_104_20)) (.g 4 8 8)) (.g 4 4 8)) (.s 47 47) (.g 8 46 4))
  (.s 5 47) (.g 4 8 4)) (.n 91 (.n 95 (.n 93 (.s 2 91) (.s 3 93) (.n 97 (.s 2 95) (.s 1 96) (.n 10
  (.n 101 (.s 6 95) (.s 5 96) tree12_104_21) (.s 5 5) (.g 10 47 4)))) (.s 1 95) (.g 8 47 4)) (.s 5
  91) (.g 4 47 4)))) (.g 8 8 8))) (.n 46 (.s 2 46) (.n 47 (.n 41 (.s 6 41) (.s 5 41) (.n 8 (.s 2
  6) (.n 38 (.n 36 (.s 2 36) (.n 85 (.s 38 47) (.n 37 (.n 84 (.s 37 47) (.s 1 84) (.g 3 41 4)) (.s
  1 36) (.g 3 4 3)) (.g 4 41 4)) (.g 3 3 3)) (.s 8 38) (.g 4 4 3)) (.g 3 8 3))) (.s 1 46) (.g 3 4
  4)) (.g 3 3 4))) (.s 1 5) (.n 50 (.s 2 48) tree12_104_22 (.g 4 6 4))) (.n 50 (.s 2 48) (.n 49
  (.n 51 (.s 2 49) (.s 1 50) (.n 96 (.s 48 48) (.n 95 (.n 46 (.s 2 46) (.s 46 50) (.n 100 (.n 97
  (.s 2 95) (.s 1 96) (.n 52 (.s 48 52) (.n 53 (.n 42 (.s 42 53) (.n 101 (.s 48 53) (.n 43 (.n 59
  (.n 91 (.s 43 48) (.n 11 (.s 11 48) (.n 90 (.n 102 (.s 2 100) (.s 1 101) (.n 31 (.s 31 59) (.s
  11 31) (.g 31 31 4))) (.s 1 90) (.g 4 46 4)) (.g 11 46 4)) (.g 5 46 4)) (.s 42 59) (.g 4 5 5))
  (.s 1 42) (.g 4 43 5)) (.g 5 46 5)) (.g 5 42 5)) (.s 1 52) (.g 4 53 4)) (.g 5 52 4))) (.s 50 50)
  (.g 4 46 5))) (.s 1 95) (.g 4 51 4)) (.g 5 51 4))) (.s 1 49) (.g 4 5 4)) (.g 5 5 4))

def tree12_104_24 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.n 9 (.n 7 (.s 2 5) (.s 3 7) (.n 84 (.s 9 84) (.s 10 84)
  (.g 7 7 7))) (.s 1 9) (.g 9 46 4)) (.g 10 45 4)) (.g 3 3 4)) (.n 6 (.n 10 (.n 89 (.n 3 (.s 3 3)
  (.n 51 (.n 53 (.s 2 51) (.s 5 48) (.n 97 (.n 99 (.s 2 97) (.s 5 94) (.n 8 (.s 2 6) (.s 3 5) (.n
  96 (.n 7 (.s 7 89) (.n 90 (.s 6 90) (.n 14 (.n 101 (.n 91 (.s 2 89) (.s 1 90) (.n 43 (.n 12 (.s
  2 10) (.s 5 7) (.n 98 (.s 2 96) (.n 41 (.s 2 41) (.s 7 41) (.n 85 (.n 11 (.s 11 85) (.n 18 (.n 9
  (.s 9 9) (.n 39 (.n 42 (.s 42 43) (.s 42 48) (.n 86 (.s 10 86) (.n 83 (.s 2 83) (.s 3 83) (.n 24
  (.s 6 18) (.s 24 24) (.n 50 (.s 39 50) (.s 48 50) (.n 102 (.s 6 96) (.n 103 (.s 2 101) (.s 1
  102) (.n 59 (.n 21 (.s 18 21) (.n 27 (.n 13 (.s 13 14) (.n 35 (.n 37 (.s 2 35) (.s 11 37) (.n 26
  (.s 26 59) (.s 5 21) (.g 26 37 4))) (.s 13 35) (.g 8 35 4)) (.g 13 42 4)) (.s 21 27) (.g 24 27
  4)) (.g 21 42 4)) (.s 11 48) (.g 4 59 4))) (.g 12 50 4))))) (.g 4 42 4))) (.s 9 39) (.g 12 39
  4)) (.g 4 9 4)) (.s 7 11) (.g 18 41 4)) (.g 4 11 8)) (.s 5 85) (.g 4 41 4))) (.g 12 46 4))) (.s
  5 43) (.g 8 43 4))) (.s 7 94) (.g 8 53 4)) (.s 7 7) (.g 14 45 4)) (.g 4 46 4)) (.g 7 8 8)) (.s
  48 48) (.g 8 8 8)))) (.s 3 94) (.g 4 53 4))) (.s 3 48) (.g 4 51 4)) (.g 3 3 4)) (.s 5 89) (.g 4
  45 4)) (.s 5 5) (.g 10 45 4)) (.s 1 5) (.g 6 49 4)) (.g 4 5 4)

def tree12_104_25 : Tree :=
  .n 6 (.n 8 (.s 2 6) (.n 9 (.n 7 (.s 2 7) (.s 1 7) (.n 96 (.n 87 (.s 9 87) (.n 90 (.s 6 90) (.n
  95 (.n 89 (.s 6 89) (.s 1 89) (.g 4 45 4)) (.s 8 87) (.g 10 45 4)) (.g 10 10 7)) (.g 7 10 7))
  (.s 48 48) (.g 7 49 4))) (.s 1 8) (.g 9 45 4)) (.g 4 10 8)) (.n 5 (.n 54 (.n 27 (.s 27 27) (.n 3
  (.s 2 3) (.s 3 3) (.n 12 (.n 7 (.s 2 5) (.s 1 6) (.n 21 (.n 17 (.s 5 12) (.n 16 (.s 5 16) (.s 1
  16) (.g 3 16 3)) (.g 7 17 7)) (.s 6 21) (.g 3 21 7))) (.s 6 6) (.g 3 12 3))) (.g 27 27 4)) (.s 6
  48) (.g 4 10 4)) (.s 1 5) (.g 4 5 4)) (.n 24 (.n 11 (.n 9 (.s 2 9) (.n 8 (.n 3 (.s 3 8) (.n 12
  (.s 12 12) (.s 3 9) (.n 22 (.s 2 22) (.n 58 (.s 11 47) (.n 80 (.n 91 (.s 11 80) (.n 82 (.s 2 80)
  (.s 9 82) (.g 10 12 6)) (.g 6 45 4)) (.s 22 58) (.g 10 10 6)) (.g 6 12 4)) (.g 12 22 6))) (.g 3
  6 4)) (.s 1 8) (.g 4 10 8)) (.g 9 45 4)) (.n 12 (.s 12 12) (.s 1 11) (.n 22 (.s 2 22) (.s 11 11)
  (.g 12 22 6))) (.n 96 (.n 23 (.s 23 24) (.n 72 (.s 24 72) (.n 95 (.n 93 (.s 2 93) (.n 70 (.n 68
  (.s 2 68) (.n 91 (.n 5 (.s 5 91) (.n 44 (.s 44 47) (.n 89 (.s 2 89) (.n 28 (.n 43 (.n 17 (.n 30
  (.s 2 28) (.n 60 (.s 17 43) (.s 30 30) (.g 10 10 4)) (.g 4 30 6)) (.s 17 72) (.g 17 17 6)) (.s 1
  43) (.g 11 43 4)) (.s 5 23) (.g 6 28 6)) (.g 4 45 4)) (.g 10 44 4)) (.g 4 5 4)) (.s 23 68) (.g 6
  45 4)) (.g 4 4 6)) (.s 23 70) (.g 4 6 6)) (.g 4 49 4)) (.s 23 72) (.g 6 49 4)) (.g 6 6 6)) (.g
  11 23 6)) (.s 48 48) (.g 11 45 4))) (.s 24 24) (.g 10 24 6))

def tree12_104_26 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 7 (.n 9 (.s 2 7) (.n 8 (.s 2 8) (.s 1 8) (.n 96 (.n 89 (.s 7 89) (.n 14
  (.s 7 7) (.s 5 9) (.n 98 (.s 2 96) (.s 9 89) (.g 4 14 8))) (.g 4 45 4)) (.s 48 48) (.g 8 8 8)))
  (.g 9 45 4)) (.n 8 (.s 2 8) (.s 1 7) (.n 6 (.n 96 (.n 12 (.s 2 10) (.s 5 7) (.n 3 (.s 3 3) (.n
  41 (.s 6 41) (.s 7 41) (.n 53 (.s 6 47) (.s 5 48) (.n 17 (.n 27 (.s 10 17) (.n 20 (.s 10 10) (.s
  7 20) (.n 34 (.s 17 17) (.s 7 27) (.g 20 34 4))) (.g 27 27 4)) (.n 16 (.s 6 10) (.s 1 16) (.n 20
  (.s 10 10) (.s 3 17) (.n 34 (.n 13 (.s 13 34) (.n 68 (.s 34 34) (.n 85 (.n 38 (.s 38 47) (.n 76
  (.n 9 (.s 9 76) (.n 81 (.s 34 47) (.s 13 68) (.n 29 (.s 29 47) (.s 9 29) (.g 12 29 4))) (.g 4 9
  4)) (.s 38 38) (.g 16 20 4)) (.g 16 38 4)) (.s 17 68) (.g 4 41 4)) (.g 8 20 4)) (.g 13 41 4))
  (.s 17 17) (.g 20 34 4)))) (.n 98 (.s 2 96) (.n 50 (.n 97 (.s 47 50) (.s 1 97) (.g 4 53 4)) (.s
  48 50) (.g 4 50 4)) (.g 17 41 4))))) (.g 3 12 3))) (.s 48 48) (.g 8 8 8)) (.s 1 5) (.g 6 8 8)))
  (.n 8 (.s 2 8) (.n 12 (.s 2 10) (.n 20 (.s 10 10) (.s 8 12) (.g 4 20 7)) (.g 12 12 7)) (.g 7 7
  8))) (.g 4 5 4)) (.n 5 (.n 9 (.n 11 (.s 2 9) (.s 1 10) (.n 3 (.s 2 3) (.n 38 (.s 9 38) (.s 10
  38) (.n 7 (.s 2 5) (.s 3 7) (.n 13 (.n 20 (.n 8 (.s 5 8) (.n 27 (.s 20 27) (.n 16 (.n 17 (.n 12
  (.s 5 12) (.n 18 (.s 2 16) (.s 8 10) (.n 36 (.s 16 20) (.s 12 36) (.g 18 36 4))) (.g 12 12 7))
  (.s 10 17) (.g 7 17 7)) (.s 8 8) (.g 16 38 4)) (.g 27 27 4)) (.g 7 7 8)) (.s 10 10) (.g 4 20 7))
  (.s 3 10) (.g 11 13 7)))) (.g 4 11 3))) (.s 1 9) (.g 9 45 4)) (.s 5 5) (.g 4 5 4)) tree12_104_25

def tree12_104_27 : Tree :=
  .n 89 (.n 91 (.s 2 89) (.n 92 (.n 19 (.s 19 70) (.s 3 19) (.n 94 (.s 2 92) (.s 3 91) (.n 35 (.s
  35 35) (.n 90 (.s 2 90) (.s 1 90) (.n 25 (.n 46 (.s 24 46) (.n 27 (.s 2 25) (.n 50 (.s 25 25)
  (.n 85 (.n 7 (.s 7 85) (.n 83 (.s 2 83) (.s 35 48) (.n 39 (.n 23 (.s 2 23) (.s 1 22) (.n 20 (.n
  45 (.s 6 39) (.s 1 45) (.n 5 (.s 5 20) (.s 5 22) (.g 5 45 4))) (.s 7 20) (.g 20 23 4))) (.s 7
  39) (.g 4 39 4))) (.g 7 47 4)) (.s 35 50) (.g 19 26 4)) (.g 4 50 4)) (.g 27 27 4)) (.g 4 46 4))
  (.s 3 22) (.g 25 25 4))) (.g 19 35 4)))) (.s 1 91) (.g 26 26 4)) (.g 4 47 4)) (.n 92 (.n 86 (.s
  6 86) (.s 3 86) (.n 23 (.n 90 (.s 2 90) (.s 1 89) (.n 25 (.s 2 23) (.s 3 22) (.g 25 25 4))) (.s
  1 22) (.g 23 23 4))) (.s 3 89) (.g 26 26 4)) (.n 23 (.n 45 (.n 21 (.s 2 21) (.s 1 21) (.n 25 (.s
  2 23) (.s 3 22) (.n 69 (.s 24 45) (.n 90 (.s 45 45) (.n 91 (.n 51 (.s 6 45) (.s 3 48) (.n 68 (.s
  2 68) (.s 1 68) (.n 72 (.s 2 70) (.s 3 69) (.n 11 (.n 93 (.s 2 91) (.s 3 90) (.n 5 (.s 5 6) (.n
  27 (.n 16 (.s 11 16) (.n 8 (.s 2 6) (.s 3 5) (.n 9 (.s 2 9) (.n 7 (.n 14 (.s 7 7) (.s 5 9) (.g
  14 14 4)) (.s 7 9) (.g 4 7 4)) (.g 4 9 8))) (.g 16 16 4)) (.s 5 22) (.g 26 27 4)) (.n 8 (.s 2 6)
  (.n 9 (.s 2 9) (.s 1 8) (.g 9 9 5)) (.g 4 5 8)))) (.s 11 11) (.g 11 21 4))))) (.s 1 90) (.g 4 47
  4)) (.g 25 25 4)) (.g 4 25 4)))) (.s 3 45) (.g 4 45 4)) (.s 1 22) (.g 23 26 4))

def tree12_104_28 : Tree :=
  .n 60 (.n 84 (.s 24 60) (.n 36 (.s 24 36) (.s 12 36) (.n 6 (.n 3 (.s 3 3) (.n 66 (.s 6 60) (.n
  18 (.s 6 18) (.s 18 48) (.n 62 (.s 2 60) (.n 54 (.s 6 54) (.s 12 54) (.n 5 (.n 7 (.s 2 5) (.n 10
  (.s 5 5) (.s 3 7) (.g 4 10 4)) (.g 7 7 4)) (.n 7 (.n 8 (.s 2 6) (.s 3 5) (.n 96 (.n 94 (.s 2 94)
  (.n 95 (.n 88 (.s 7 88) (.n 76 (.n 52 (.s 24 52) (.n 9 (.s 2 7) (.s 3 9) (.n 53 (.s 7 53) (.s 1
  52) (.g 4 9 4))) (.g 4 8 4)) (.s 12 76) (.g 18 18 4)) (.g 4 4 8)) (.s 1 94) (.g 8 47 4)) (.g 18
  36 4)) (.s 12 84) (.g 8 8 8))) (.s 5 7) (.g 7 7 4)) (.n 9 (.n 50 (.n 59 (.s 9 50) (.s 3 59) (.g
  4 5 5)) (.s 12 50) (.g 5 5 4)) (.s 3 9) (.g 5 9 4)))) (.g 4 18 4))) (.g 4 22 4)) (.g 3 3 3)) (.s
  6 6) (.n 72 (.n 70 (.s 2 70) (.n 82 (.n 80 (.s 2 80) (.n 68 (.n 66 (.s 2 66) (.n 96 (.s 24 72)
  (.s 12 84) (.n 14 (.s 14 68) (.s 14 66) (.g 14 22 6))) (.g 4 22 4)) (.s 12 68) (.g 6 22 4)) (.g
  4 36 4)) (.s 12 70) (.g 6 36 4)) (.g 4 6 6)) (.s 12 72) (.g 6 6 6)))) (.g 22 22 4)) (.s 12 48)
  (.n 7 (.n 5 (.s 2 5) (.n 10 (.n 3 (.s 3 7) (.n 8 (.s 2 8) (.s 3 5) (.n 96 (.n 9 (.s 2 7) (.s 3
  9) (.n 98 (.s 2 96) (.n 103 (.s 7 96) (.s 5 98) (.g 4 9 9)) (.g 9 9 8))) (.s 48 48) (.g 8 8 8)))
  (.g 3 4 4)) (.s 5 5) (.g 10 10 4)) (.g 5 5 5)) (.n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.s 3 7) (.g
  10 10 4)) (.g 3 4 4)) (.s 5 7) (.g 5 5 5)) (.n 13 (.n 96 (.n 94 (.s 2 94) (.n 11 (.s 2 11) (.s 1
  11) (.n 98 (.s 2 96) (.n 99 (.n 3 (.s 3 96) (.n 91 (.n 5 (.s 5 91) (.n 78 (.s 13 78) (.n 10 (.n
  81 (.s 10 81) (.s 3 78) (.g 4 7 7)) (.s 5 5) (.g 10 10 4)) (.g 4 4 7)) (.g 5 5 5)) (.s 3 91) (.g
  4 47 4)) (.g 3 4 4)) (.s 1 98) (.g 7 22 7)) (.g 11 47 4))) (.g 7 47 4)) (.s 48 48) (.g 4 22 7))
  (.s 1 12) (.g 7 13 4)))

def tree12_104_29 : Tree :=
  .n 90 (.s 2 90) (.n 91 (.n 89 (.s 2 89) (.s 1 89) (.n 45 (.n 93 (.s 2 91) (.s 3 90) (.n 6 (.n 49
  (.n 51 (.s 2 49) (.s 3 48) (.n 42 (.s 42 49) (.s 42 48) (.n 86 (.s 6 86) (.n 94 (.s 2 92) (.n 95
  (.n 43 (.s 2 43) (.s 43 43) (.n 87 (.n 5 (.s 5 87) (.n 10 (.n 99 (.n 7 (.s 7 92) (.n 41 (.n 85
  (.s 2 85) (.s 1 85) (.n 8 (.s 2 6) (.s 1 7) (.n 96 (.n 9 (.s 9 87) (.n 103 (.n 11 (.s 11 92) (.n
  37 (.n 66 (.s 37 66) (.n 33 (.n 23 (.s 10 23) (.n 46 (.s 41 46) (.s 23 23) (.n 98 (.s 2 96) (.n
  97 (.s 2 95) (.s 1 97) (.n 14 (.s 10 14) (.s 3 11) (.g 14 43 4))) (.g 12 46 4))) (.g 4 23 4))
  (.s 33 33) (.g 12 33 4)) (.g 4 22 4)) (.s 11 37) (.g 8 37 4)) (.g 11 42 4)) (.s 9 94) (.g 12 51
  4)) (.g 4 9 8)) (.s 48 48) (.g 4 12 8)))) (.s 7 41) (.g 12 41 4)) (.g 4 7 4)) (.s 5 94) (.g 12
  47 4)) (.s 5 5) (.g 10 43 4)) (.g 5 22 4)) (.s 1 86) (.g 4 43 4))) (.s 1 94) (.g 4 51 4)) (.g 12
  42 4)) (.g 4 42 4)))) (.s 1 48) (.g 4 49 4)) (.s 3 3) (.g 6 47 4))) (.s 3 45) (.g 4 45 4))) (.s
  1 90) (.g 4 47 4)) (.n 46 (.s 46 46) (.n 23 (.n 25 (.s 2 23) (.n 28 (.n 5 (.s 5 23) (.n 64 (.s
  28 64) (.n 94 (.s 2 92) (.s 46 48) (.n 6 (.n 32 (.n 50 (.n 38 (.s 6 32) (.n 27 (.s 23 27) (.n 42
  (.s 42 50) (.n 74 (.s 24 50) (.n 84 (.n 15 (.n 99 (.s 15 84) (.s 25 74) (.g 12 47 4)) (.s 15 27)
  (.g 12 15 4)) (.s 38 46) (.g 22 22 4)) (.g 12 22 4)) (.g 12 42 4)) (.g 27 27 4)) (.g 12 38 4))
  (.s 25 25) (.g 4 50 4)) (.s 32 32) (.g 22 32 4)) (.s 1 5) (.g 12 22 6))) (.g 12 12 4)) (.g 5 22
  4)) (.s 3 25) (.g 22 28 4)) (.g 25 25 4)) (.s 23 23) (.g 4 23 4)) (.g 4 46 4))

def tree12_104_30 : Tree :=
  .n 3 (.n 5 (.s 2 3) (.n 6 (.s 3 3) (.s 1 5) (.n 21 (.s 3 21) (.n 26 (.s 2 24) (.s 5 21) (.n 27
  (.s 3 24) (.s 21 27) (.n 8 (.n 10 (.s 2 8) (.s 5 5) (.n 96 (.n 72 (.s 24 72) (.n 93 (.s 3 93)
  (.s 21 72) (.g 6 47 4)) (.g 6 26 4)) (.s 48 48) (.g 10 26 6))) (.n 56 (.n 58 (.s 2 56) (.n 66
  (.n 79 (.n 68 (.s 2 66) (.n 76 (.s 3 76) (.s 8 68) (.g 4 12 6)) (.g 6 22 4)) (.s 21 58) (.g 12
  27 4)) (.s 8 58) (.g 4 22 4)) (.g 6 12 4)) (.s 8 48) (.g 4 12 4)) (.n 96 (.n 72 (.s 24 72) (.n
  93 (.s 3 93) (.s 21 72) (.g 6 47 4)) (.g 6 26 4)) (.s 48 48) (.g 4 12 8))))) (.g 6 21 4))) (.g 5
  22 4)) (.n 92 tree12_104_29 (.n 91 (.n 89 (.s 2 89) (.s 3 89) (.n 45 (.n 93 (.s 2 91) (.s 1 92)
  (.n 6 (.n 49 (.n 46 (.s 45 46) (.s 46 46) (.n 90 (.s 45 45) (.n 98 (.s 49 49) (.n 51 (.s 2 49)
  (.s 3 48) (.n 95 (.n 8 (.s 2 6) (.s 8 90) (.n 96 (.n 5 (.s 5 91) (.n 103 (.n 7 (.s 7 96) (.n 41
  (.n 97 (.s 2 95) (.s 1 97) (.n 10 (.n 53 (.n 35 (.s 6 35) (.n 31 (.s 10 31) (.n 13 (.n 66 (.s 13
  53) (.s 31 35) (.g 4 22 4)) (.s 13 35) (.g 4 13 8)) (.g 22 31 4)) (.g 22 35 4)) (.s 5 48) (.g 4
  53 4)) (.s 3 7) (.g 10 47 4))) (.s 7 41) (.g 8 41 4)) (.g 4 7 4)) (.s 5 98) (.g 12 51 4)) (.g 5
  22 4)) (.s 48 48) (.g 4 12 8))) (.s 3 92) (.g 4 51 4))) (.g 12 46 4)) (.g 4 46 4))) (.s 1 48)
  (.g 4 49 4)) (.s 3 3) (.g 6 47 4))) (.s 3 45) (.g 4 45 4))) (.s 1 91) (.g 4 47 4)) (.n 26 (.s 2
  24) (.n 23 (.n 74 (.n 25 (.s 2 23) (.s 1 25) (.n 27 (.n 51 (.s 23 51) (.s 3 48) (.n 29 (.s 2 27)
  (.s 3 26) (.n 98 (.s 24 74) (.n 50 (.s 23 27) (.s 48 50) (.n 6 (.n 8 (.s 2 6) (.n 5 (.n 7 (.s 2
  5) (.s 1 7) (.g 4 7 4)) (.s 3 5) (.g 5 5 4)) (.g 4 8 8)) (.s 3 3) (.g 4 6 4))) (.g 29 29 4))))
  (.s 1 26) (.g 25 27 4))) (.s 26 48) (.g 12 22 4)) (.s 3 23) (.g 4 23 4)) (.g 26 26 4))) (.g 3 4
  4)

def tree12_104_31 : Tree :=
  .n 67 (.n 91 (.s 24 67) (.n 25 (.n 49 (.s 24 25) (.s 1 48) (.n 92 (.s 25 67) (.s 1 91) (.n 26
  (.s 2 24) (.n 74 (.n 99 (.s 25 74) (.n 8 (.n 66 (.s 8 66) (.n 40 (.n 64 (.s 24 40) (.n 65 (.s 2
  65) (.s 1 64) (.n 13 (.n 5 (.s 5 8) (.n 21 (.s 8 13) (.s 5 21) (.g 4 21 4)) (.g 4 5 4)) (.s 13
  13) (.g 12 13 4))) (.g 12 12 4)) (.s 26 40) (.g 12 40 4)) (.g 4 22 4)) (.s 8 91) (.g 4 8 8)) (.g
  12 47 4)) (.s 26 48) (.g 12 22 4)) (.g 26 26 4)))) (.n 66 (.n 64 (.s 2 64) (.n 26 (.s 2 24) (.s
  1 25) (.n 92 (.n 90 (.s 2 90) (.s 1 90) (.n 46 (.s 46 46) (.n 65 (.s 2 65) (.s 1 64) (.n 21 (.n
  3 (.s 3 21) (.n 88 (.s 21 67) (.s 3 88) (.g 22 26 4)) (.g 3 4 4)) (.s 21 25) (.g 4 21 4))) (.g 4
  46 4))) (.s 1 91) (.g 26 26 4))) (.g 12 12 4)) (.s 25 66) (.g 4 22 4)) (.n 90 (.n 69 (.s 2 67)
  (.n 66 (.s 24 66) (.n 3 (.n 64 (.s 3 64) (.n 92 (.s 2 90) (.s 1 91) (.n 5 (.s 2 3) (.s 5 64) (.g
  5 47 4))) (.g 12 12 4)) (.s 3 66) (.g 3 4 4)) (.g 4 22 4)) (.g 4 25 4)) (.s 1 90) (.g 25 25 4)))
  (.g 4 47 4)) (.n 66 (.n 64 (.s 2 64) (.n 3 (.n 68 (.s 2 66) (.s 1 67) (.n 16 (.n 63 (.s 3 63)
  (.s 1 63) (.n 19 (.s 3 16) (.s 19 48) (.g 4 19 4))) (.s 16 48) (.g 12 16 4))) (.s 3 64) (.g 3 4
  4)) (.g 12 12 4)) (.s 1 66) (.g 4 22 4)) tree12_104_30

def tree12_104_32 : Tree :=
  .n 46 (.n 92 (.s 46 46) (.n 91 (.n 45 (.s 45 46) (.s 3 45) (.n 89 (.s 2 89) (.s 3 89) (.g 4 45
  4))) (.s 1 91) (.g 4 47 4)) (.g 4 8 8)) (.n 92 (.n 94 (.s 2 92) (.s 46 48) (.n 10 (.n 21 (.n 27
  (.s 6 21) (.n 23 (.s 2 21) (.s 23 23) (.n 71 (.s 21 71) (.n 68 (.n 72 (.n 19 (.s 2 19) (.s 19
  27) (.n 78 (.s 6 72) (.n 82 (.s 10 72) (.n 7 (.n 75 (.s 7 68) (.s 3 75) (.n 11 (.s 10 11) (.s 11
  71) (.g 11 24 4))) (.s 7 71) (.g 7 47 4)) (.g 19 23 4)) (.g 19 19 4))) (.s 1 71) (.g 8 24 4))
  (.s 3 68) (.g 4 24 4)) (.g 8 23 4))) (.g 27 27 4)) (.n 27 (.n 25 (.s 2 25) (.s 21 25) (.n 69 (.s
  27 69) (.s 21 48) (.g 4 25 4))) (.s 21 27) (.g 27 27 4)) (.n 82 (.s 10 82) (.n 85 (.n 7 (.s 7
  85) (.n 79 (.s 6 79) (.s 3 79) (.n 83 (.s 2 83) (.s 1 82) (.n 39 (.n 33 (.s 6 33) (.n 15 (.n 30
  (.s 15 15) (.s 3 30) (.g 24 30 4)) (.s 15 33) (.g 15 24 4)) (.g 21 33 4)) (.s 7 39) (.g 4 39
  4)))) (.g 7 47 4)) (.s 3 82) (.g 21 24 4)) (.g 21 21 4))) (.s 5 5) (.g 4 10 8))) (.s 46 46) (.g
  4 8 8)) (.n 90 (.s 6 90) (.n 94 (.s 2 94) (.n 91 (.n 95 (.n 85 (.s 6 85) (.s 5 85) (.n 89 (.s 2
  89) (.s 1 89) (.n 45 (.n 93 (.s 2 91) (.s 1 93) (.n 49 (.n 97 (.s 2 95) (.s 3 94) (.n 10 (.n 43
  (.s 2 43) (.s 5 43) (.n 87 (.n 9 (.s 9 87) (.n 14 (.n 7 (.s 7 7) (.n 41 (.n 51 (.s 2 49) (.s 3
  48) (.n 99 (.n 42 (.s 42 45) (.s 42 48) (.n 86 (.s 10 86) (.n 12 (.s 2 10) (.s 3 9) (.n 39 (.s 2
  39) (.s 9 39) (.n 83 (.n 13 (.s 13 83) (.n 81 (.s 2 81) (.s 5 81) (.n 16 (.s 2 14) (.s 3 13) (.n
  102 (.s 6 96) (.n 101 (.s 2 99) (.s 1 101) (.n 22 (.n 57 (.n 19 (.s 19 22) (.n 29 (.n 15 (.s 14
  15) (.n 33 (.n 38 (.s 38 45) (.s 19 19) (.n 23 (.s 6 23) (.n 35 (.s 2 33) (.s 13 35) (.n 26 (.s
  26 57) (.s 3 23) (.g 26 35 4))) (.g 23 38 4))) (.s 15 33) (.g 8 33 4)) (.g 15 42 4)) (.s 19 29)
  (.g 12 29 4)) (.g 19 42 4)) (.s 9 48) (.g 4 57 4)) (.s 9 13) (.g 22 39 4))) (.g 16 46 4)))) (.g
  4 13 8)) (.s 3 83) (.g 4 39 4)))) (.g 4 42 4))) (.s 5 94) (.g 8 51 4))) (.s 7 41) (.g 4 41 4))
  (.g 7 46 4)) (.s 5 9) (.g 14 43 4)) (.g 4 9 8)) (.s 3 87) (.g 4 43 4))) (.s 5 5) (.g 10 47 4)))
  (.s 1 48) (.g 4 49 4))) (.s 3 45) (.g 4 45 4)))) (.s 1 94) (.g 8 47 4)) (.s 1 90) (.g 4 47 4))
  (.g 8 46 4)) (.g 4 46 4))

def tree12_104_33 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 96 (.n 5 (.n 91 (.s 5 91) (.n 94 (.s 2 94) (.s 3 91) (.n 7 (.s 2 5) (.n
  8 (.s 2 6) (.s 1 7) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 8))) (.g 7 47 4))) (.g 4 47 4)) (.n 8 (.s
  2 6) (.s 3 5) tree12_104_32) (.n 49 (.n 98 (.s 2 96) (.n 102 (.s 6 96) (.n 101 (.n 51 (.s 2 49)
  (.s 3 48) (.n 95 (.s 6 95) (.s 3 95) (.g 4 51 4))) (.s 1 101) (.g 4 47 5)) (.g 5 47 5)) (.g 24
  24 5)) (.s 1 48) (.g 4 5 4))) (.s 48 48) (.n 8 (.s 2 6) (.n 9 (.n 7 (.s 2 7) (.s 1 7) (.n 49 (.n
  51 (.s 2 49) (.s 3 48) (.g 4 7 4)) (.s 1 48) (.g 7 49 4))) (.s 1 8) (.g 9 47 4)) (.g 8 8 8)))
  (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3) (.s 1 5) (.n 49 (.n 98 (.s 49 49) (.n 50 (.n 99 (.s 49 50) (.s
  1 98) (.n 7 (.n 12 (.n 25 (.s 25 25) (.n 9 (.s 2 7) (.n 42 (.s 7 42) (.s 6 42) (.n 96 (.n 97 (.n
  104 (.s 7 97) (.s 6 98) (.n 19 (.s 7 12) (.s 6 19) (.n 8 (.n 88 (.s 8 88) (.n 87 (.n 79 (.s 8
  79) (.s 9 79) (.g 5 24 5)) (.s 1 87) (.g 5 42 4)) (.g 24 24 4)) (.s 1 8) (.g 5 19 8)))) (.s 1
  97) (.g 5 42 5)) (.s 48 48) (.g 4 42 5))) (.g 4 5 9)) (.g 24 25 5)) (.s 6 6) (.g 12 47 4)) (.s 1
  6) (.g 5 24 7))) (.s 48 50) (.g 5 5 4)) (.g 24 24 5)) (.s 1 48) (.g 4 5 4))) (.s 3 3) (.g 3 4
  4)) (.n 90 (.n 88 (.s 2 88) (.n 3 (.n 93 (.s 3 90) (.n 5 (.s 2 3) (.s 5 88) (.n 92 (.s 2 90) (.s
  1 92) (.g 5 47 4))) (.g 6 47 4)) (.n 91 (.n 45 (.s 45 45) (.s 3 45) (.n 89 (.s 2 89) (.s 1 88)
  (.g 4 45 4))) (.s 3 88) (.g 4 47 4)) (.g 3 4 4)) (.g 24 24 4)) (.n 91 (.n 93 (.s 2 91) (.n 3 (.n
  88 (.s 3 88) (.n 89 (.s 2 89) (.s 1 88) (.n 5 (.s 2 3) (.s 5 88) (.g 5 24 6))) (.g 24 24 4)) (.s
  3 90) (.g 3 4 4)) (.g 6 47 4)) (.s 1 90) (.g 4 47 4)) (.g 6 24 6))

def tree12_104_34 : Tree :=
  .n 1 (.s 1 1) (.n 47 (.n 49 (.s 2 47) (.s 1 48) (.n 45 (.s 2 45) (.n 93 (.n 46 (.s 46 47) (.s 1
  45) (.n 3 (.n 90 (.s 3 90) (.s 45 45) (.g 4 46 4)) (.s 3 45) (.g 3 3 4))) (.s 45 48) (.g 4 49
  4)) (.n 94 (.s 47 47) (.n 93 (.n 46 (.s 46 47) (.s 46 48) (.n 95 (.s 2 93) (.s 1 94)
  tree12_104_24)) (.s 1 93) (.g 4 49 4)) tree12_104_26))) (.s 1 47) (.n 24 (.n 22 (.s 2 22) (.n 26
  (.s 2 24) (.s 22 26) (.n 70 (.n 6 (.n 3 (.s 3 3) tree12_104_27 (.g 3 4 4)) (.n 3 (.n 12 (.s 12
  12) (.s 6 6) (.n 5 (.s 2 3) (.s 1 5) (.n 67 (.s 3 67) (.n 66 (.n 64 (.s 2 64) (.n 58 (.n 56 (.s
  2 56) (.n 60 (.s 2 58) (.n 57 (.n 59 (.s 2 57) (.s 1 59) (.g 4 5 5)) (.s 1 56) (.g 5 12 4)) (.g
  5 5 5)) (.g 4 12 4)) (.s 6 58) (.g 4 4 5)) (.g 12 12 4)) (.s 1 66) (.g 4 12 5)) (.g 5 12 5))))
  (.s 3 3) (.g 3 4 4)) (.n 68 (.s 2 68) (.n 90 (.n 92 (.s 2 90) (.n 91 (.n 93 (.s 2 91) (.s 1 92)
  (.g 6 47 4)) (.s 1 91) (.g 4 47 4)) (.g 26 26 4)) (.s 22 68) (.g 4 26 6)) (.g 4 4 6))) (.s 22
  48) (.g 4 26 4))) (.n 12 (.s 12 12) tree12_104_28 tree12_104_31)) (.s 24 24) tree12_104_33)) (.n
  12 (.n 24 (.s 12 12) (.s 24 24) (.n 10 (.s 2 10) (.n 38 (.n 58 (.n 20 (.s 20 38) (.s 10 10) (.n
  6 (.s 6 6) (.n 42 (.n 54 (.s 12 42) (.s 6 48) (.g 20 24 1)) (.s 6 42) (.g 1 1 4)) (.g 4 6 1)))
  (.s 10 48) (.g 24 24 1)) (.s 10 38) (.g 4 24 1)) (.g 4 10 1))) (.n 3 (.n 6 (.s 3 3) (.s 6 6) (.n
  5 (.s 2 3) (.n 17 (.n 15 (.s 2 15) (.n 20 (.s 3 17) (.s 5 15) (.g 4 6 1)) (.g 1 4 1)) (.s 5 12)
  (.g 1 6 1)) (.n 60 (.n 57 (.s 3 57) (.n 45 (.n 15 (.s 15 45) (.n 42 (.s 3 42) (.s 15 42) (.g 1 1
  4)) (.g 1 4 1)) (.s 12 45) (.g 1 4 4)) (.g 1 6 5)) (.s 12 48) (.g 4 6 5)))) (.n 15 (.n 45 (.n 60
  (.s 15 45) (.s 12 48) (.n 5 (.n 10 (.s 5 5) (.n 7 (.s 2 5) (.s 3 7) (.n 13 (.s 2 13) (.s 3 10)
  (.g 7 13 4))) (.g 10 10 4)) (.n 10 (.n 25 (.s 10 15) (.n 17 (.s 2 15) (.s 5 12) (.n 6 (.n 28 (.n
  8 (.s 2 6) (.s 3 5) (.n 22 (.s 6 22) (.s 3 22) (.g 4 8 1))) (.s 3 25) (.g 1 17 1)) (.s 3 3) (.g
  1 6 1))) (.g 25 25 1)) (.s 5 5) (.g 10 10 4)) (.g 5 5 5))) (.s 3 45) (.g 1 4 4)) (.s 3 12) (.g 1
  4 1)) (.n 36 (.n 18 (.s 18 18) (.n 34 (.s 2 34) (.n 14 (.n 16 (.s 2 14) (.s 16 18) (.g 3 3 1))
  (.s 14 34) (.g 1 3 1)) (.g 1 3 3)) (.g 4 4 1)) (.s 12 36) (.g 3 3 3))) (.g 1 1 1))

def tree12_104_35 : Tree :=
  .n 4 (.s 2 2) (.n 8 (.n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) (.n 80 (.n 72 (.s 8 72) (.n 82 (.s 2
  80) (.s 10 72) (.n 16 (.s 8 8) (.n 88 (.s 8 80) (.s 16 72) (.n 14 (.n 7 (.s 7 7) (.n 22 (.s 8
  14) (.n 11 (.n 12 (.s 2 12) (.s 4 12) (.n 1 (.s 1 1) (.n 78 (.s 2 78) (.n 94 (.s 14 80) (.s 16
  78) (.n 17 (.n 28 (.s 11 17) (.n 3 (.s 3 8) (.s 1 3) (.n 26 (.n 32 (.n 52 (.s 26 26) (.n 48 (.s
  32 48) (.s 4 48) (.g 6 12 3)) (.g 6 52 3)) (.s 4 28) (.g 32 32 3)) (.s 4 22) (.g 26 26 3))) (.g
  6 28 6)) (.s 1 16) (.g 17 17 6))) (.g 6 12 6)) (.g 1 1 1))) (.s 4 7) (.g 11 11 6)) (.g 6 22 6))
  (.g 6 6 7)) (.s 4 10) (.g 14 14 6))) (.g 6 16 6))) (.g 6 6 6)) tree12_104_0 (.n 14 tree12_104_1
  (.s 4 10) (.g 6 14 6)))) tree12_104_13) (.s 4 4) (.n 1 (.s 1 1) (.n 5 (.n 3 (.s 2 3) (.s 1 3)
  tree12_104_14) (.s 1 4) tree12_104_15) tree12_104_16)) (.n 48 (.n 1 (.s 1 1) tree12_104_23 (.n
  10 (.n 12 (.s 2 10) (.n 24 (.s 24 24) (.s 12 12) (.n 38 (.s 10 38) (.n 58 (.s 10 48) (.n 50 (.s
  2 48) (.s 12 38) (.n 20 (.s 10 10) (.s 20 38) (.g 20 20 1))) (.g 24 24 1)) (.g 4 24 1))) (.g 1 1
  1)) (.n 60 (.n 12 (.s 12 48) (.n 24 (.s 24 24) (.s 12 12) (.n 58 (.s 2 58) (.n 46 (.s 2 46) (.s
  12 46) (.n 5 (.n 3 (.s 2 3) (.n 7 (.s 2 5) (.s 3 7) (.g 7 7 1)) (.g 3 3 4)) (.s 5 5) (.g 1 5
  4))) (.g 24 24 1))) (.g 1 1 1)) (.n 50 (.s 2 48) (.s 10 50) (.n 5 (.n 20 (.n 15 (.s 5 15) (.n 18
  (.s 2 18) (.n 45 (.n 9 (.n 36 (.s 9 36) (.s 18 18) (.g 4 36 1)) (.s 9 9) (.g 1 9 4)) (.s 15 45)
  (.g 1 4 4)) (.g 4 4 1)) (.g 1 4 1)) (.s 10 10) (.g 20 20 1)) (.s 5 5) (.g 5 5 4))) (.n 5 (.n 46
  (.s 2 46) (.n 3 (.s 2 3) (.n 7 (.s 2 5) (.s 3 7) (.n 43 (.s 5 43) (.s 3 43) (.g 7 43 1))) (.n 36
  (.n 12 (.s 12 36) (.n 34 (.s 2 34) (.s 12 34) (.g 1 3 3)) (.g 1 1 1)) (.s 10 36) (.g 3 3 3)))
  (.g 4 46 1)) (.s 5 5) (.g 5 5 5))) (.n 24 (.s 24 24) (.n 12 (.n 60 (.s 12 48) (.n 30 (.n 18 (.s
  12 18) (.n 42 (.s 12 30) (.s 18 24) (.g 1 1 4)) (.g 4 4 1)) (.s 30 30) (.g 10 10 1)) (.g 10 10
  4)) (.s 12 12) (.g 1 1 1)) (.g 4 10 1)))) tree12_104_34 (.g 4 4 4))

def tree12_104_36 : Tree :=
  .n 70 (.s 10 70) (.n 72 (.n 62 (.s 10 62) (.s 8 62) (.n 1 (.n 5 (.s 1 4) (.n 68 (.s 4 68) (.s 2
  68) (.n 3 (.s 1 3) (.s 2 3) (.n 16 (.n 35 (.n 26 (.s 10 16) (.n 32 (.s 16 16) (.n 31 (.s 4 31)
  (.s 5 26) (.n 64 (.s 16 64) (.s 32 32) (.g 3 31 3))) (.g 6 32 3)) (.g 6 26 3)) (.s 35 35) (.g 3
  35 3)) (.s 8 8) (.g 16 16 3)))) (.g 6 6 5)) (.s 1 1) (.g 1 1 6))) (.s 2 70) (.g 6 6 6)) (.n 5
  (.s 5 5) (.n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 7 (.s 3 4) (.s 2 5) (.n 77 (.s 3 77) (.n 84 (.s 4 80)
  (.n 72 (.n 82 (.s 10 72) (.s 2 82) (.g 6 6 7)) (.s 5 72) (.g 6 6 6)) (.g 7 7 7)) (.g 1 6 7))))
  (.s 2 3) (.n 7 (.n 20 (.s 10 10) (.n 40 (.s 40 40) (.s 20 20) (.n 73 (.s 7 73) (.n 76 (.s 4 76)
  (.n 84 (.s 4 80) (.s 8 76) (.n 12 (.n 18 (.n 14 (.s 4 10) (.n 36 (.s 18 18) (.n 34 (.n 37 (.n 27
  (.s 7 27) (.n 103 (.n 66 (.s 37 66) (.n 39 (.n 51 (.s 12 39) (.n 16 (.s 4 12) (.s 2 14) (.n 24
  (.s 10 24) (.s 24 27) (.g 16 24 3))) (.g 3 51 3)) (.s 27 39) (.g 3 6 3)) (.g 3 3 6)) (.s 27 76)
  (.g 3 70 3)) (.g 27 27 3)) (.s 36 37) (.g 3 37 3)) (.s 2 34) (.g 6 34 3)) (.g 3 3 3)) (.g 14 40
  3)) (.s 2 18) (.g 6 18 6)) (.s 8 12) (.g 12 12 6))) (.g 6 40 3)) (.g 3 40 3))) (.g 20 20 3)) (.s
  2 5) (.g 3 7 6))) (.g 5 5 6))

def tree12_104_37 : Tree :=
  .n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 12 (.n 22 (.s 10 12) (.s 8 14) (.g 6 6 1)) (.s 2 12) (.g 1 1
  1))) (.n 5 (.s 5 5) (.s 2 3) (.n 7 (.n 11 (.s 4 7) (.s 3 8) (.n 17 (.s 7 10) (.s 3 14) (.n 1 (.n
  9 (.s 1 9) (.n 60 (.n 61 (.s 1 60) (.n 70 (.s 10 60) (.s 9 61) (.g 5 5 6)) (.g 5 6 5)) (.n 62
  (.n 72 (.s 10 62) (.n 70 (.n 71 (.s 1 70) (.n 73 (.n 83 (.s 10 73) (.n 74 (.s 1 73) (.s 2 72)
  (.n 12 (.n 18 (.n 82 (.s 12 70) (.n 84 (.n 85 (.s 1 84) (.s 2 83) (.n 30 (.s 12 18) (.s 30 30)
  (.g 5 30 5))) (.s 2 82) (.g 17 17 5)) (.g 5 17 6)) (.s 9 9) (.g 6 18 5)) (.s 2 12) (.g 12 12
  5))) (.g 6 17 6)) (.s 2 71) (.g 6 17 5)) (.g 5 6 6)) (.s 2 70) (.g 5 5 6)) (.g 5 17 5)) (.s 2
  60) (.g 6 6 5)) (.g 5 5 5)) (.g 9 11 6)) (.s 1 1) (.g 1 6 1)))) (.s 7 7) (.g 5 5 7))) (.n 7 (.n
  17 (.s 7 10) (.n 25 (.n 15 (.s 10 15) (.s 2 15) (.n 5 (.s 5 5) (.n 35 (.s 10 25) (.n 18 (.s 7
  18) (.s 17 18) (.n 32 (.s 7 25) (.n 21 (.s 4 21) (.s 14 21) (.n 13 (.n 9 (.s 4 9) (.s 5 9) (.n
  12 (.s 12 13) (.s 2 12) (.n 1 (.n 38 (.s 13 25) (.n 36 (.n 72 (.s 36 36) (.n 37 (.s 1 36) (.s 2
  35) (.n 76 (.n 104 (.n 51 (.s 25 51) (.n 79 (.s 25 79) (.n 41 (.n 49 (.s 13 36) (.s 2 49) (.n 16
  (.s 16 25) (.s 2 14) (.g 3 16 3))) (.s 38 41) (.g 9 41 3)) (.g 12 37 3)) (.g 3 18 3)) (.s 32 72)
  (.g 37 37 3)) (.s 38 38) (.g 9 37 3))) (.g 21 21 3)) (.s 2 36) (.g 3 3 3)) (.g 12 38 3)) (.s 1
  1) (.g 1 1 1)))) (.s 5 8) (.n 37 (.n 46 (.n 44 (.s 7 37) (.n 36 (.s 10 36) (.s 8 36) (.g 3 3 3))
  (.g 6 44 3)) (.s 14 32) (.g 3 13 3)) (.s 2 35) (.g 13 37 3)))) (.g 18 32 3))) (.g 15 35 3)) (.g
  15 15 5))) (.s 8 17) (.g 25 25 3)) (.g 3 17 6)) (.s 7 7) (.g 3 7 7))

def tree12_104_38 : Tree :=
  .n 82 (.s 6 76) (.s 12 70) (.n 16 (.n 7 (.s 1 6) (.n 17 (.s 1 16) (.n 22 (.s 6 16) (.n 60 (.s 16
  60) (.n 11 (.n 27 (.s 11 16) (.n 20 (.s 4 16) (.s 2 20) (.n 75 (.s 1 75) (.n 80 (.s 4 76) (.n 77
  (.s 1 76) (.s 2 75) (.n 92 (.s 16 76) (.s 12 80) (.n 32 (.s 16 16) (.n 38 (.s 38 38) (.s 22 38)
  (.n 87 (.s 11 76) (.s 7 80) (.n 13 (.n 9 (.s 4 9) (.s 2 7) (.n 64 (.n 68 (.s 4 64) (.s 2 68) (.g
  9 9 5)) (.s 32 32) (.g 5 9 5))) (.n 21 (.n 93 (.n 25 (.s 4 21) (.s 2 25) (.n 97 (.s 4 93) (.s 17
  80) (.n 9 (.n 85 (.s 9 76) (.n 98 (.n 102 (.s 4 98) (.s 17 85) (.n 26 (.n 47 (.s 21 26) (.s 13
  47) (.g 5 47 5)) (.s 13 13) (.g 26 26 5))) (.s 13 85) (.g 10 38 5)) (.g 10 25 5)) (.s 2 7) (.g 9
  38 5)))) (.s 13 80) (.g 5 38 5)) (.s 8 13) (.g 21 21 5)) (.n 14 (.n 19 (.n 24 (.n 68 (.n 90 (.s
  14 76) (.n 98 (.n 25 (.s 1 24) (.s 2 25) (.n 95 (.s 19 76) (.n 34 (.s 34 34) (.s 2 32) (.n 97
  (.s 1 97) (.s 2 95) (.g 13 34 5))) (.g 20 25 5))) (.s 8 90) (.g 10 38 5)) (.g 20 20 5)) (.s 2
  68) (.g 5 13 5)) (.s 2 22) (.g 13 24 5)) (.s 2 17) (.g 13 19 5)) (.s 2 12) (.g 13 14 5))))) (.g
  10 32 5)))) (.g 10 20 5)) (.g 5 20 5))) (.g 5 27 5)) (.s 11 11) (.g 11 11 5)) (.g 5 5 5)) (.g 10
  22 5)) (.g 5 17 5)) (.g 5 7 7)) (.s 8 8) (.g 16 16 5))

def tree12_104_39 : Tree :=
  .n 96 (.n 90 (.s 6 90) (.n 93 (.n 98 (.n 82 (.s 14 82) (.s 8 82) (.n 16 (.n 17 (.s 1 16) (.n 22
  (.s 6 16) (.n 87 (.s 6 87) (.s 3 87) (.n 32 (.s 16 16) (.n 92 (.s 1 92) (.s 2 90) (.n 102 (.s 4
  98) (.s 12 90) (.n 79 (.s 14 79) (.s 3 76) (.n 24 (.n 84 (.s 9 84) (.s 8 76) (.n 29 (.n 25 (.s 1
  24) (.s 3 22) (.n 100 (.s 4 96) (.n 103 (.n 49 (.s 49 49) (.s 17 32) (.n 104 (.s 1 103) (.n 28
  (.s 1 28) (.s 28 76) (.n 88 (.n 44 (.s 44 44) (.s 12 32) (.n 99 (.s 1 98) (.n 23 (.s 1 23) (.s
  23 76) (.n 78 (.n 39 (.s 39 39) (.s 7 32) (.n 13 (.s 1 13) (.n 94 (.s 1 93) (.n 21 (.n 26 (.n 47
  (.s 21 26) (.s 47 47) (.g 5 47 5)) (.s 13 13) (.g 26 26 5)) (.s 8 13) (.g 21 21 5)) (.g 5 39 5))
  (.g 13 39 5))) (.s 2 76) (.g 5 23 5))) (.g 5 44 5))) (.s 2 88) (.g 10 28 5))) (.g 5 49 5))) (.s
  3 100) (.g 15 38 5)) (.g 25 25 5))) (.s 3 29) (.g 5 29 5))) (.s 2 22) (.g 5 24 5))))) (.g 5 32
  5))) (.g 10 22 5)) (.g 15 17 5)) (.s 8 8) (.g 16 16 5))) (.s 8 90) (.g 10 38 5)) (.s 3 90) (.g 5
  38 5)) (.g 20 20 5)) (.n 93 (.n 98 (.n 103 (.n 94 (.s 1 93) (.s 2 94) (.n 99 (.s 1 98) (.s 3 96)
  (.n 11 (.n 22 (.s 11 11) (.n 44 (.n 104 (.s 1 103) (.s 8 96) (.n 16 (.n 49 (.s 44 49) (.n 27 (.s
  11 16) (.s 22 27) (.g 27 27 5)) (.g 5 49 5)) (.s 8 8) (.g 16 38 5))) (.s 22 22) (.g 5 44 5)) (.g
  22 22 5)) (.s 3 8) (.g 11 38 5)))) (.s 7 96) (.g 15 38 5)) (.s 2 96) (.g 10 38 5)) (.s 3 93) (.g
  5 38 5)) (.n 23 (.s 4 19) (.n 31 (.n 30 (.s 1 30) (.s 7 23) (.n 16 (.n 17 (.s 1 16) (.n 93 (.n
  84 (.s 9 84) (.s 8 76) (.n 29 (.n 60 (.s 29 31) (.n 99 (.s 6 93) (.s 23 76) (.n 34 (.n 37 (.s 6
  31) (.s 23 37) (.n 92 (.s 1 92) (.n 75 (.n 41 (.s 34 41) (.n 44 (.s 31 44) (.s 3 41) (.g 5 44
  5)) (.g 5 41 5)) (.s 17 75) (.g 5 20 5)) (.g 5 37 5))) (.s 17 17) (.g 15 34 5))) (.g 5 5 5)) (.s
  12 17) (.g 5 29 5))) (.s 17 76) (.g 5 38 5)) (.n 84 (.n 70 (.s 14 70) (.n 93 (.s 9 84) (.s 23
  70) (.g 5 38 5)) (.g 5 15 5)) (.s 8 76) (.g 17 17 5))) (.s 7 16) (.g 16 30 5))) (.s 8 23) (.g 15
  31 5)) (.g 23 23 5))

def tree12_104_40 : Tree :=
  .n 74 (.n 70 (.s 4 70) (.n 68 (.s 6 68) (.s 2 68) (.n 9 (.n 13 (.s 4 9) (.n 78 (.s 4 74) (.s 2
  76) (.n 14 (.n 18 (.s 4 14) (.n 23 (.s 9 14) (.n 60 (.s 14 60) (.n 15 (.s 1 14) (.s 2 13) (.n 3
  (.s 1 3) (.n 75 (.s 1 74) (.n 80 (.s 6 74) (.n 83 (.s 9 74) (.s 3 80) (.n 28 (.s 14 14) (.n 73
  (.s 1 73) (.s 2 73) (.n 20 (.s 6 14) (.s 2 18) (.n 88 (.s 14 74) (.s 8 80) (.n 37 (.s 37 37) (.s
  23 37) (.n 11 (.n 85 (.s 11 74) (.n 92 (.n 25 (.s 11 14) (.s 2 23) (.n 46 (.s 46 46) (.s 18 28)
  (.n 101 (.s 9 92) (.n 93 (.s 1 92) (.s 8 85) (.n 38 (.n 19 (.s 19 19) (.n 95 (.n 98 (.s 6 92)
  (.s 3 98) (.n 24 (.s 14 24) (.n 103 (.s 11 92) (.s 2 101) (.n 32 (.s 6 32) (.s 8 24) (.n 21 (.s
  21 74) (.s 2 19) (.g 21 32 5)))) (.g 24 24 5))) (.s 19 76) (.g 20 25 5)) (.g 19 19 5)) (.s 38
  38) (.g 5 38 5))) (.g 5 46 5)))) (.s 7 85) (.g 5 37 5)) (.g 15 20 5)) (.s 2 11) (.n 98 (.n 12
  (.s 6 6) (.n 92 (.s 6 92) (.s 12 80) (.g 5 37 5)) (.g 11 12 5)) (.s 18 80) (.g 11 37 5)))))))
  (.g 5 28 5))) (.g 15 15 5)) (.g 10 15 5)) (.g 3 15 5))) (.g 5 5 5)) (.g 5 23 5)) (.g 10 18 5))
  (.s 7 7) (.g 14 14 5))) (.g 5 13 5)) (.s 2 7) (.g 9 9 5))) (.g 10 10 5)) (.s 2 74) (.n 14 (.n 12
  (.s 6 6) (.n 19 (.n 15 (.s 1 14) (.s 7 8) (.n 9 (.n 20 (.s 1 19) (.s 8 12) (.n 38 (.s 19 19) (.s
  38 38) (.n 3 (.s 1 3) tree12_104_39 (.g 3 5 3)))) (.s 2 7) (.g 9 15 5))) (.s 7 12) (.g 5 19 5))
  (.g 12 12 5)) (.s 7 7) (.g 10 14 5))

def tree12_104_41 : Tree :=
  .n 14 (.n 28 (.s 14 14) (.n 41 (.s 41 41) (.s 13 28) (.n 96 (.s 14 82) (.n 98 (.s 16 82) (.s 2
  96) (.n 7 (.s 1 6) (.n 103 (.s 21 82) (.s 7 96) (.n 48 (.n 12 (.s 1 11) (.n 24 (.s 24 24) (.s 12
  12) (.g 24 24 5)) (.g 12 41 5)) (.s 48 48) (.g 5 48 5))) (.g 7 41 5))) (.g 5 41 5))) (.g 5 28
  5)) (.n 28 (.n 7 (.s 1 6) (.s 7 7) (.n 12 (.s 1 11) (.s 2 12) (.n 31 (.n 62 (.s 31 31) (.n 60
  (.n 64 (.s 4 60) (.s 2 62) (.g 7 7 5)) (.s 2 60) (.g 5 5 5)) (.g 5 7 5)) (.n 18 (.n 64 (.s 18
  64) (.n 67 (.n 95 (.s 28 67) (.s 31 64) (.g 10 15 7)) (.s 3 64) (.g 5 12 5)) (.g 7 7 5)) (.s 13
  18) (.g 15 18 5)) (.n 86 (.s 4 82) (.n 88 (.s 6 82) (.s 2 86) (.g 7 31 5)) (.g 5 31 5))))) (.s
  14 14) (.g 5 28 5)) (.n 12 (.s 1 11) (.n 78 (.s 4 78) (.n 75 (.n 80 (.n 74 (.s 1 74) (.n 79 (.s
  1 79) (.n 20 (.s 1 20) (.s 8 12) (.n 90 (.n 84 (.s 4 80) (.n 25 (.s 1 25) (.s 12 13) (.n 89 (.s
  1 89) (.n 81 (.s 1 80) (.s 2 79) (.n 17 (.s 1 16) (.n 19 (.n 18 (.s 1 18) (.n 23 (.s 4 19) (.n
  60 (.n 86 (.s 4 82) (.s 2 84) (.n 22 (.s 1 21) (.n 100 (.n 39 (.s 21 39) (.s 17 22) (.n 99 (.s 1
  99) (.n 91 (.s 1 90) (.s 2 89) (.n 36 (.n 37 (.s 1 36) (.s 37 37) (.n 101 (.s 1 100) (.s 2 99)
  (.g 14 37 5))) (.s 13 23) (.g 5 36 5))) (.g 10 39 5))) (.s 22 78) (.g 25 25 5)) (.g 14 22 5)))
  (.s 18 60) (.g 5 5 5)) (.g 10 23 5)) (.g 15 18 5)) (.s 2 17) (.g 14 19 5)) (.g 14 17 5))) (.g 14
  25 5))) (.g 14 20 5)) (.s 12 78) (.g 20 20 5))) (.g 14 15 5)) (.g 10 14 5)) (.s 2 78) (.g 15 15
  5)) (.s 3 75) (.g 10 15 5)) (.g 14 14 5)) (.g 12 14 5))

def tree12_104_42 : Tree :=
  .n 26 (.n 13 (.s 13 13) (.n 83 (.s 1 82) (.n 70 (.n 80 (.n 86 (.s 4 82) (.s 3 83) (.n 91 (.s 11
  80) (.s 8 83) (.n 96 (.s 16 80) (.s 13 83) (.n 41 (.s 41 41) (.n 9 (.n 18 (.s 9 9) (.n 23 (.n 36
  (.n 20 (.s 1 20) (.s 2 18) (.n 85 (.n 101 (.s 16 85) (.s 18 83) (.n 46 (.s 23 23) (.n 39 (.s 16
  23) (.s 2 39) (.n 12 (.s 1 11) (.n 14 (.s 9 14) (.s 2 12) (.n 37 (.s 1 36) (.s 37 46) (.g 14 37
  5))) (.g 12 39 5))) (.g 5 46 5))) (.s 2 83) (.g 15 20 5))) (.s 18 18) (.g 5 36 5)) (.s 18 23)
  (.g 23 23 5)) (.g 18 18 5)) (.n 18 (.n 36 (.s 18 18) (.n 23 (.n 7 (.s 1 6) (.s 2 7) (.n 34 (.s
  11 23) (.s 2 34) (.g 7 34 5))) (.s 13 23) (.g 23 23 5)) (.g 5 36 5)) (.s 9 9) (.g 18 18 5)) (.n
  32 (.s 6 26) (.n 64 (.s 6 64) (.s 32 32) (.g 5 9 5)) (.g 9 32 5))) (.g 5 41 5))))) (.s 3 80) (.g
  15 15 5)) (.s 13 70) (.g 5 15 5)) tree12_104_41) (.g 13 13 5)) (.n 13 (.n 24 (.s 11 13) (.s 2
  24) (.n 98 (.s 16 82) (.n 34 (.s 13 21) (.s 8 26) (.n 95 (.s 13 82) (.s 3 95) (.n 7 (.s 1 6) (.n
  9 (.s 4 9) (.s 2 7) (.n 100 (.n 69 (.s 13 69) (.n 83 (.s 1 82) (.n 94 (.s 6 94) (.n 104 (.s 4
  100) (.n 75 (.n 68 (.n 35 (.n 64 (.s 4 64) (.n 40 (.s 35 40) (.s 40 64) (.g 5 40 5)) (.g 5 9 5))
  (.s 35 69) (.g 10 35 5)) (.s 26 68) (.g 9 9 5)) (.s 8 75) (.g 10 15 5)) (.g 5 9 9)) (.g 10 34
  5)) (.g 9 24 5)) (.g 9 10 5)) (.s 2 98) (.g 5 5 9))) (.g 10 15 7)))) (.g 24 24 5))) (.s 13 13)
  (.g 13 13 5)) (.n 81 (.s 1 81) (.n 86 (.s 4 82) (.n 78 (.s 4 78) (.s 3 78) (.n 83 (.s 1 82) (.s
  2 81) (.n 7 (.s 1 6) (.n 14 (.n 18 (.s 4 14) (.n 88 (.s 6 82) (.s 2 86) (.n 12 (.s 1 11) (.n 19
  (.n 93 (.s 11 82) (.s 7 86) (.n 17 (.s 1 16) (.n 38 (.s 19 19) (.n 20 (.s 1 19) (.s 2 18) (.n 96
  (.s 14 82) (.n 98 (.s 16 82) (.s 2 96) (.n 24 (.n 43 (.s 19 24) (.s 38 43) (.g 5 43 5)) (.s 7
  17) (.g 24 24 5))) (.g 20 26 5))) (.g 5 38 5)) (.g 17 26 5))) (.s 7 12) (.g 19 19 5)) (.g 12 26
  5))) (.g 10 18 5)) (.s 7 7) (.g 14 14 5)) (.g 7 26 5)))) (.g 10 26 5)) (.g 5 26 5))

def tree12_104_43 : Tree :=
  .n 98 (.n 49 (.s 49 49) (.s 22 27) (.n 104 (.s 6 98) (.n 92 (.s 6 92) (.s 12 92) (.n 37 (.s 16
  21) (.n 97 (.s 1 97) (.s 7 97) (.n 42 (.s 21 21) (.n 60 (.n 102 (.s 4 98) (.s 2 102) (.n 26 (.n
  47 (.s 21 26) (.n 39 (.s 21 39) (.s 2 37) (.n 94 (.s 4 94) (.s 47 47) (.g 5 39 5))) (.g 5 47 5))
  (.s 8 18) (.g 26 26 5))) (.s 18 42) (.g 5 5 5)) (.g 5 42 5))) (.g 5 37 5))) (.g 5 49 5))) (.n 80
  (.n 85 (.n 90 (.n 95 (.n 100 (.n 86 (.s 1 85) (.s 12 86) (.n 31 (.n 91 (.s 1 90) (.s 7 91) (.n
  36 (.n 101 (.s 1 100) (.s 3 98) (.n 9 (.n 23 (.s 9 14) (.n 46 (.n 75 (.n 60 (.s 14 46) (.n 39
  (.s 36 39) (.s 12 27) (.n 94 (.s 1 94) (.n 92 (.s 46 46) (.s 2 92) (.n 37 (.s 1 36) (.s 23 37)
  (.g 5 37 5))) (.g 5 39 5))) (.g 5 5 5)) (.s 23 75) (.g 5 20 5)) (.s 23 23) (.g 5 46 5)) (.g 5 23
  5)) (.s 2 7) (.n 32 (.s 1 31) (.n 64 (.s 16 64) (.s 32 32) (.g 5 9 5)) (.g 9 32 5)))) (.s 18 18)
  (.g 5 36 5))) (.s 13 18) (.g 5 31 5))) (.s 2 98) (.g 15 35 5)) (.s 3 95) (.g 10 35 5)) (.s 8 90)
  (.g 5 35 5)) (.s 13 85) (.g 5 30 5)) (.s 18 80) (.g 5 25 5)) (.n 24 (.n 38 (.s 14 24) (.n 60 (.n
  65 (.n 36 (.s 24 36) (.s 2 36) (.n 39 (.s 21 39) (.s 12 27) (.n 19 (.n 43 (.s 19 24) (.n 70 (.n
  91 (.s 21 70) (.n 94 (.s 24 70) (.s 3 91) (.g 5 39 5)) (.g 5 36 5)) (.s 27 43) (.g 5 15 5)) (.g
  5 43 5)) (.s 2 17) (.n 29 (.n 89 (.s 24 65) (.n 43 (.s 14 29) (.n 91 (.n 70 (.s 21 70) (.s 27
  43) (.g 5 15 5)) (.s 2 89) (.g 5 36 5)) (.g 5 43 5)) (.g 19 20 5)) (.s 2 27) (.g 19 29 5)))))
  (.s 27 38) (.g 5 10 5)) (.s 22 38) (.g 5 5 5)) (.g 10 38 5)) (.s 2 22) (.g 24 24 5))

def tree12_104_44 : Tree :=
  .n 78 (.n 39 (.s 39 39) (.s 12 27) (.n 94 (.s 16 78) (.n 99 (.s 21 78) (.n 72 (.s 6 72) (.s 22
  72) (.n 3 (.s 1 3) (.n 14 (.n 13 (.s 1 13) (.n 92 (.s 14 78) (.s 2 92) (.n 37 (.s 16 21) (.n 74
  (.s 4 74) (.s 37 37) (.n 19 (.n 97 (.s 19 78) (.s 2 97) (.n 42 (.s 21 21) (.n 79 (.s 1 78) (.s
  37 42) (.n 24 (.n 102 (.s 24 78) (.s 3 99) (.n 26 (.n 47 (.s 21 26) (.s 47 47) (.g 5 47 5)) (.s
  13 13) (.g 26 26 5))) (.s 2 22) (.g 5 24 5))) (.g 5 42 5))) (.s 2 17) (.g 5 19 5))) (.g 5 37
  5))) (.g 13 13 5)) (.s 2 12) (.n 74 (.s 4 74) (.n 37 (.s 16 21) (.s 37 37) (.n 97 (.n 101 (.s 4
  97) (.s 2 99) (.g 14 37 5)) (.s 2 97) (.g 10 37 5))) (.g 10 14 5))) (.g 3 39 3))) (.g 10 39 5))
  (.g 5 39 5))) (.n 70 (.n 85 (.n 90 (.n 95 (.n 100 (.n 49 (.s 21 49) (.s 22 27) (.n 3 (.s 1 3)
  (.n 104 (.s 4 100) (.n 86 (.s 1 85) (.s 8 78) (.n 26 (.n 13 (.s 13 13) (.n 65 (.n 96 (.s 1 95)
  (.s 8 96) (.n 101 (.s 1 100) (.s 3 101) (.n 44 (.s 21 44) (.s 17 27) (.n 99 (.s 1 99) (.n 91 (.s
  1 90) (.s 8 91) (.n 14 (.n 18 (.s 4 14) (.n 31 (.n 60 (.n 46 (.s 14 46) (.n 23 (.n 32 (.s 1 31)
  (.s 32 46) (.n 9 (.s 9 14) (.s 2 7) (.g 9 32 5))) (.s 23 23) (.g 23 23 5)) (.g 5 46 5)) (.s 18
  60) (.g 5 5 5)) (.s 13 18) (.g 5 31 5)) (.g 18 18 5)) (.s 2 12) (.n 32 (.s 6 26) (.n 37 (.s 11
  26) (.n 69 (.s 1 69) (.s 32 37) (.g 5 14 5)) (.g 14 37 5)) (.g 14 32 5)))) (.g 5 44 5))))) (.s
  13 65) (.g 5 10 5)) (.g 13 13 5)) (.s 26 78) (.g 10 26 5))) (.g 5 49 5)) (.g 3 49 3))) (.s 22
  78) (.g 25 25 5)) (.s 17 78) (.g 20 25 5)) (.s 12 78) (.g 15 25 5)) (.s 7 78) (.g 10 25 5)) (.s
  8 70) (.g 5 15 5)) (.n 14 (.n 3 (.s 1 3) (.n 13 (.s 1 13) (.n 18 (.s 4 14) (.n 30 (.s 14 16) (.s
  3 27) (.n 35 (.s 14 21) (.s 8 27) tree12_104_43)) (.g 10 18 5)) (.g 13 13 5)) (.g 3 25 5)) (.s 2
  12) (.g 14 14 5))

def tree12_104_45 : Tree :=
  .n 21 (.n 82 (.n 3 (.s 1 3) tree12_104_42 (.n 7 (.s 1 6) (.n 41 (.s 41 41) (.n 48 (.n 49 (.s 1
  48) (.s 8 41) (.n 9 (.n 14 (.n 23 (.s 9 14) (.n 68 (.s 14 68) (.n 31 (.n 45 (.s 14 31) (.s 23
  45) (.g 5 10 3)) (.s 8 23) (.g 15 31 3)) (.g 3 15 5)) (.g 23 23 3)) (.s 7 7) (.g 5 14 3)) (.s 2
  7) (.g 9 10 3))) (.s 7 41) (.g 3 15 3)) (.g 5 41 3)) (.g 3 3 7))) (.n 80 (.n 74 (.s 6 74) (.s 8
  74) (.n 12 (.s 1 11) (.n 14 (.n 13 (.s 1 13) (.n 84 (.s 4 80) (.s 2 82) (.n 7 (.s 1 6) (.n 17
  (.s 1 16) (.n 19 (.n 20 (.s 1 19) (.s 7 13) (.n 90 (.n 94 (.s 4 90) (.s 12 82) (.n 22 (.s 1 21)
  (.n 39 (.n 60 (.s 21 39) (.s 22 60) (.g 5 5 5)) (.s 17 22) (.g 5 39 5)) (.g 22 22 5))) (.s 8 82)
  (.g 20 20 5))) (.s 2 17) (.g 5 19 5)) (.g 17 17 5)) (.g 7 7 7))) (.g 13 13 5)) (.s 2 12) (.g 10
  14 5)) (.g 12 12 5))) (.s 2 80) (.g 15 15 5)) (.n 7 (.s 1 6) (.n 17 (.s 1 16) (.n 22 (.s 1 21)
  (.n 27 (.s 6 21) (.n 25 (.s 4 21) (.s 2 25) (.n 20 (.s 1 20) (.s 2 20) (.n 12 (.s 1 11)
  tree12_104_44 (.g 12 20 5)))) (.g 5 27 5)) (.g 10 22 5)) (.g 15 17 5)) (.g 5 7 7))) (.n 13 (.n
  19 (.s 6 13) (.s 2 19) (.n 7 (.s 1 6) (.n 29 (.s 13 16) (.s 8 21) (.n 9 (.s 4 9) (.s 2 7) (.n 17
  (.s 1 16) (.n 14 (.s 1 13) (.s 7 7) (.n 12 (.s 1 11) (.n 24 (.s 11 13) (.s 7 17) (.n 20 (.s 4
  16) (.s 8 12) (.n 60 (.n 73 (.s 13 60) (.n 90 (.n 94 (.s 4 90) (.s 21 73) (.g 15 29 5)) (.s 17
  73) (.g 20 20 5)) (.g 9 14 5)) (.n 68 (.n 64 (.s 4 64) (.n 69 (.s 1 68) (.n 79 (.s 11 68) (.n 90
  (.n 100 (.n 89 (.s 1 89) (.n 104 (.s 4 100) (.n 83 (.n 32 (.s 16 16) (.s 32 32) (.n 87 (.s 4 83)
  (.s 2 87) (.g 5 32 5))) (.s 21 83) (.g 9 24 5)) (.g 5 9 9)) (.g 10 29 5)) (.s 21 79) (.g 5 5 9))
  (.s 21 69) (.g 20 20 5)) (.g 5 24 5)) (.g 5 14 5)) (.g 5 9 5)) (.s 8 60) (.g 9 9 5)) (.g 5 5
  5)))) (.g 12 14 5))) (.g 9 17 5)))) (.g 7 19 5))) (.s 8 13) (.g 13 13 5)) (.g 5 21 5)

def tree12_104_46 : Tree :=
  .n 76 (.n 70 (.s 6 70) (.n 72 (.s 4 72) (.s 2 70) (.n 12 (.s 6 6) tree12_104_38 (.g 10 12 5)))
  (.g 10 10 5)) (.n 7 (.s 1 6) tree12_104_40 (.n 84 (.n 80 (.s 4 80) (.n 85 (.s 1 84) (.n 90 (.s 6
  84) (.n 82 (.n 87 (.n 78 (.s 4 78) (.s 2 76) (.n 14 (.n 18 (.s 4 14) (.n 70 (.s 14 70) (.n 62
  (.n 88 (.s 1 87) (.s 2 88) (.n 13 (.s 1 13) (.n 31 (.s 31 31) (.s 13 18) (.g 7 31 5)) (.g 5 13
  7))) (.s 8 62) (.g 5 7 5)) (.g 10 10 5)) (.g 10 18 5)) (.s 14 76) (.g 14 14 5))) (.s 2 85) (.g 7
  10 7)) (.s 2 80) (.g 5 7 7)) (.g 10 10 7)) (.g 5 10 7)) (.g 5 5 7)) (.s 8 76) (.g 7 7 7))) (.n
  16 (.n 11 (.n 15 (.s 1 15) (.n 13 (.n 7 (.s 1 6) (.s 7 8) (.n 3 (.s 1 3) (.n 19 (.s 6 13) (.n 21
  (.n 17 (.s 1 16) (.s 2 15) (.n 9 (.s 4 9) (.n 12 (.s 1 11) (.s 3 9) (.n 24 (.s 11 13) (.s 9 15)
  (.n 60 (.n 81 (.s 21 60) (.n 79 (.n 90 (.s 11 79) (.s 9 81) (.g 10 10 7)) (.s 2 79) (.g 5 24 5))
  (.g 7 24 5)) (.n 69 (.n 79 (.n 65 (.s 4 65) (.n 80 (.s 1 79) (.s 15 65) (.g 5 5 7)) (.g 5 10 5))
  (.s 19 60) (.g 5 24 5)) (.s 9 60) (.g 7 12 5)) (.g 5 5 5)))) (.g 9 17 5))) (.s 2 19) (.g 5 21
  5)) (.g 7 19 5)) (.g 3 3 7))) (.s 2 13) (.g 13 13 5)) tree12_104_45) (.n 13 (.n 3 (.s 1 3) (.s 3
  8) (.n 7 (.s 1 6) (.n 22 (.s 6 16) (.s 11 11) (.n 9 (.s 4 9) (.s 2 7) (.n 17 (.s 1 16) (.n 24
  (.n 23 (.s 1 23) (.n 40 (.s 16 24) (.s 17 23) (.g 5 5 3)) (.g 23 23 3)) (.s 7 17) (.g 22 24 3))
  (.g 9 17 5)))) (.g 3 3 7))) (.s 2 11) (.g 13 13 5)) (.n 15 (.s 1 15) (.n 7 (.s 1 6) (.s 7 8) (.n
  60 (.n 64 (.s 4 60) (.n 66 (.s 6 60) (.s 2 64) (.g 5 11 5)) (.g 7 7 5)) (.n 62 (.n 68 (.s 6 62)
  (.s 8 60) (.g 7 11 5)) (.s 2 60) (.g 5 7 5)) (.g 5 5 5))) (.g 11 15 5))) (.s 8 8) (.g 10 16 5))

def tree12_104_47 : Tree :=
  .n 80 (.n 79 (.s 1 79) (.s 3 76) (.n 84 (.s 4 80) (.s 8 76) (.n 18 (.s 18 62) (.n 9 (.n 13 (.s 4
  9) (.n 89 (.s 9 80) (.s 13 76) (.n 33 (.n 24 (.s 9 24) (.n 29 (.s 4 29) (.n 34 (.s 1 33) (.n 12
  (.n 17 (.n 31 (.s 31 31) (.s 2 29) (.n 97 (.s 17 80) (.n 32 (.s 1 32) (.s 2 32) (.n 92 (.s 12
  80) (.n 47 (.s 33 47) (.s 13 34) (.n 95 (.s 33 62) (.s 2 95) (.n 40 (.s 40 40) (.n 101 (.n 102
  (.s 1 101) (.n 74 (.s 12 62) (.s 2 74) (.n 100 (.s 1 100) (.s 2 100) (.n 20 (.n 45 (.s 12 33)
  (.n 60 (.s 20 60) (.n 30 (.n 15 (.s 15 15) (.s 2 13) (.n 90 (.n 28 (.s 28 62) (.n 14 (.n 48 (.s
  14 48) (.s 3 45) (.n 104 (.s 14 90) (.s 2 102) (.g 6 48 5))) (.s 14 14) (.g 10 14 5)) (.g 6 28
  5)) (.s 2 90) (.g 15 15 6))) (.s 30 30) (.g 5 30 6)) (.g 5 5 5)) (.g 5 45 5)) (.s 2 18) (.g 20
  20 6)))) (.g 5 47 5)) (.s 40 61) (.g 10 31 6)) (.g 5 40 5)))) (.g 10 32 5))) (.g 6 31 6))) (.s
  17 17) (.g 17 17 5)) (.s 12 12) (.g 6 12 5)) (.g 5 34 5)) (.g 5 29 5)) (.g 5 24 5)) (.s 33 33)
  (.g 6 33 5))) (.g 5 13 5)) (.s 9 9) (.g 9 9 5)) (.g 6 18 6)))) (.n 9 (.n 72 (.n 13 (.s 4 9) (.n
  73 (.s 1 72) (.s 2 71) (.n 18 (.s 9 9) (.n 31 (.s 31 31) (.s 13 18) (.n 7 (.n 11 (.s 4 7) (.s 2
  11) (.n 82 (.n 75 (.s 7 75) (.n 14 (.s 7 7) (.s 14 61) (.n 69 (.s 7 62) (.s 2 69) (.g 5 14 5)))
  (.g 5 10 6)) (.s 2 80) (.g 11 11 6))) (.n 87 (.n 86 (.s 1 86) (.n 15 (.s 15 72) (.s 2 13) (.n 81
  (.s 9 72) (.n 78 (.s 9 78) (.s 2 76) (.n 14 (.n 83 (.s 4 83) (.s 2 81) (.n 28 (.s 14 14) (.n 88
  (.s 1 87) (.s 2 86) (.n 19 (.n 33 (.s 14 19) (.s 28 33) (.g 5 33 5)) (.s 19 61) (.g 19 19 5)))
  (.g 5 28 5))) (.s 7 7) (.g 14 14 5))) (.g 6 15 6))) (.g 5 31 5)) (.s 7 80) (.g 6 31 5)) (.g 6 7
  5))) (.g 5 18 5))) (.g 5 13 5)) (.s 8 72) (.g 6 6 6)) (.s 9 71) (.g 9 9 5)) (.g 10 10 6)

def tree12_104_48 : Tree :=
  .n 71 (.n 72 (.s 1 71) (.n 80 (.n 70 (.s 1 70) (.s 2 70) (.n 5 (.s 1 4) (.n 84 (.s 4 80) (.s 8
  76) (.n 7 (.n 14 (.s 7 7) (.n 12 (.n 3 (.s 1 3) (.s 2 3) (.n 19 (.s 7 12) (.s 5 14) (.g 19 19
  3))) (.s 2 12) (.g 12 12 6)) (.g 10 14 6)) (.s 2 5) (.g 7 7 7))) (.g 10 10 5))) (.s 8 72) (.g 10
  10 6)) (.g 6 6 6)) (.n 5 (.s 1 4) (.s 5 71) (.n 3 (.s 1 3) (.n 62 (.n 61 (.s 1 61) (.n 66 (.s 4
  62) (.n 63 (.s 1 62) (.s 2 61) tree12_104_47) (.g 6 10 5)) (.g 5 6 5)) (.n 9 (.n 60 (.n 70 (.n
  13 (.s 4 9) (.n 61 (.s 1 60) (.n 75 (.n 69 (.s 1 69) (.s 2 69) (.n 14 (.n 74 (.s 1 74) (.s 2 74)
  (.n 18 (.s 4 14) (.n 80 (.n 79 (.s 1 79) (.s 3 76) (.n 23 (.s 9 14) (.n 15 (.s 1 14) (.s 2 13)
  (.n 85 (.n 81 (.s 1 80) (.n 19 (.n 84 (.s 1 84) (.s 3 81) (.n 28 (.s 9 19) (.n 90 (.n 89 (.s 1
  89) (.s 8 81) (.n 33 (.s 14 19) (.s 28 33) (.g 6 33 5))) (.s 28 62) (.g 15 15 6)) (.g 6 28 5)))
  (.s 19 62) (.g 5 19 5)) (.g 6 15 6)) (.s 23 62) (.g 10 15 6))) (.g 6 23 5))) (.s 18 62) (.g 10
  10 6)) (.g 6 18 5))) (.s 14 62) (.g 5 14 5))) (.s 13 62) (.g 5 10 6)) (.g 5 6 5)) (.g 5 13 5))
  (.s 8 62) (.g 10 10 5)) (.s 2 60) (.g 5 5 5)) (.s 9 62) (.g 9 9 5)) (.g 6 6 5)) (.g 3 5 6))) (.n
  5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 38 (.n 39 (.s 1 38) (.n 31 (.n 32 (.s 1 31) (.n 34 (.s 4
  34) (.s 2 32) (.n 7 (.s 7 31) (.s 2 5) (.g 7 34 3))) (.g 6 32 3)) (.s 8 31) (.g 10 31 3)) (.g 3
  6 3)) (.s 38 38) (.g 3 38 3))) (.g 5 6 6))

def tree12_104_49 : Tree :=
  .n 6 (.n 1 (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.s 1 6) (.s 2 5) (.n 36 (.n 40 (.s 4
  36) (.n 80 (.n 44 (.s 36 44) (.n 84 (.s 4 80) (.s 40 44) (.g 7 7 7)) (.g 7 7 3)) (.s 40 40) (.g
  3 7 7)) (.g 3 7 3)) (.n 44 (.n 40 (.s 4 40) (.n 76 (.n 80 (.s 4 76) (.s 40 40) (.g 3 7 7)) (.s
  36 40) (.g 3 3 7)) (.g 3 7 3)) (.s 8 36) (.g 7 7 3)) (.g 3 3 3)))) tree12_104_46) (.s 1 1) (.n
  12 (.s 6 6) (.n 32 (.n 16 (.s 16 16) (.s 8 8) (.n 3 (.s 3 3) (.n 36 (.s 4 32) (.n 5 (.n 28 (.s 4
  28) (.s 8 28) (.n 9 (.s 4 5) (.s 3 9) (.g 9 9 1))) (.s 2 3) (.g 1 5 1)) (.g 10 16 1)) (.g 3 3
  1))) (.n 30 (.n 24 (.s 6 24) (.s 8 24) (.n 44 (.n 34 (.s 4 30) (.s 2 32) (.n 14 (.s 14 30) (.s 2
  12) (.g 10 14 1))) (.s 12 32) (.g 10 24 1))) (.s 2 30) (.g 10 10 1)) (.n 3 (.s 3 3) (.n 11 (.n 5
  (.s 5 6) (.s 2 3) (.n 16 (.n 20 (.s 4 16) (.s 8 12) (.g 5 5 1)) (.s 8 8) (.g 1 5 1))) (.s 3 8)
  (.g 11 11 1)) (.g 1 1 3))) (.g 1 1 1))) (.s 2 6) (.n 76 (.n 72 (.s 4 72) (.n 80 (.s 4 76) (.s 8
  72) (.g 10 10 6)) (.g 6 6 6)) (.n 68 (.n 72 (.s 4 68) (.n 80 (.n 64 (.s 4 64) (.s 8 64) (.n 84
  (.s 4 80) (.s 8 76) (.n 1 (.n 12 (.s 12 68) (.n 14 (.n 7 (.s 7 7) (.n 18 (.s 4 14) (.n 5 (.s 1
  4) (.s 2 5) (.n 70 (.n 71 (.s 1 70) (.n 15 (.s 1 14) (.s 7 8) (.n 90 (.n 81 (.s 1 80) (.n 69 (.s
  1 68) (.s 2 69) (.n 13 (.s 1 13) (.n 85 (.n 17 (.s 17 68) (.n 94 (.s 4 90) (.s 13 81) (.n 34 (.s
  34 34) (.s 17 17) (.g 10 34 5))) (.g 17 17 5)) (.s 13 72) (.g 10 15 6)) (.g 6 13 5))) (.g 6 15
  6)) (.s 18 72) (.g 15 15 6))) (.g 5 6 6)) (.s 2 70) (.g 10 10 5))) (.g 6 18 6)) (.g 7 7 7)) (.s
  2 12) (.g 10 14 6)) (.g 12 12 6)) (.s 1 1) (.g 10 64 1)))) (.s 8 72) (.g 10 10 6)) (.g 6 6 6))
  (.s 8 68) (.n 1 tree12_104_48 (.s 1 1) (.n 84 (.n 80 (.s 4 80) (.n 88 (.s 4 84) (.s 8 80) (.g 10
  68 1)) (.g 10 10 6)) (.s 8 76) (.g 6 68 1)))) (.g 6 10 6))

def tree12_104_50 : Tree :=
  .n 41 (.n 48 (.n 7 (.s 7 41) (.s 2 5) (.n 40 (.s 1 40) (.n 45 (.s 4 41) (.s 5 40) (.g 7 8 3))
  (.g 3 7 3))) (.n 46 (.n 96 (.n 50 (.s 4 46) (.s 2 48) (.n 10 (.n 36 (.s 10 36) (.n 86 (.s 10 86)
  (.n 12 (.n 88 (.n 24 (.s 12 12) (.s 24 24) (.n 34 (.s 12 34) (.s 2 34) (.n 72 (.n 98 (.s 10 88)
  (.n 62 (.s 10 62) (.s 36 62) (.g 8 24 3)) (.g 34 34 3)) (.s 36 36) (.g 8 34 3)))) (.s 2 86) (.g
  8 50 3)) (.s 12 36) (.g 8 12 3)) (.g 3 3 8)) (.g 3 3 3)) (.s 5 5) (.g 10 10 3))) (.s 48 48) (.g
  8 8 8)) (.s 2 46) (.g 8 8 3)) (.n 10 (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 7 (.n 14 (.s 4
  10) (.s 5 9) (.n 46 (.n 36 (.s 10 36) (.n 92 (.s 46 46) (.n 97 (.n 96 (.s 1 96) (.n 34 (.s 7 34)
  (.s 2 34) (.n 98 (.s 1 97) (.s 2 96) (.g 34 34 3))) (.g 8 8 8)) (.s 5 92) (.g 3 14 8)) (.g 14 48
  3)) (.g 3 3 3)) (.n 92 (.n 96 (.s 4 92) (.n 91 (.s 1 91) (.s 5 91) (.g 3 8 8)) (.g 8 8 8)) (.s
  46 46) (.g 14 48 3)) (.g 8 8 3))) (.s 2 5) (.g 7 11 3))) (.g 9 9 3)) (.s 5 5) (.g 8 10 3))) (.n
  36 (.n 46 (.n 10 (.s 10 36) (.s 5 5) (.n 43 (.n 50 (.s 4 46) (.n 86 (.s 43 43) (.n 48 (.n 91 (.s
  43 48) (.s 5 86) (.g 3 8 8)) (.s 2 48) (.g 8 10 3)) (.g 3 3 8)) (.g 10 10 3)) (.s 2 41) (.g 3 10
  3))) (.s 5 41) (.g 8 8 3)) (.s 5 36) (.g 3 3 3)) (.g 3 8 3)

def tree12_104_51 : Tree :=
  .n 92 (.n 93 (.s 1 92) (.n 96 (.s 4 92) (.n 91 (.s 1 91) (.s 2 91) (.n 3 (.s 1 3) (.s 3 93) (.g
  3 8 8))) (.g 8 8 8)) (.g 5 8 8)) (.n 90 (.n 94 (.s 4 90) (.s 2 92) (.n 11 (.n 7 (.s 4 7) (.n 22
  (.s 11 11) (.n 9 (.n 15 (.s 4 11) (.s 7 15) (.n 29 (.n 70 (.n 66 (.s 4 66) (.n 73 (.n 20 (.s 9
  11) (.s 2 20) (.n 85 (.n 96 (.s 11 85) (.n 103 (.n 99 (.s 4 99) (.s 7 92) (.n 44 (.s 29 44) (.s
  22 22) (.g 5 44 5))) (.s 7 96) (.g 8 15 8)) (.g 8 8 8)) (.s 7 85) (.g 15 20 5))) (.s 7 66) (.g 8
  15 5)) (.g 8 8 5)) (.s 22 70) (.g 5 15 5)) (.s 7 22) (.g 15 29 5))) (.s 2 7) (.g 5 9 8)) (.g 22
  22 5)) (.g 7 7 8)) (.n 9 (.n 22 (.n 13 (.s 4 9) (.s 2 11) (.n 81 (.s 9 81) (.s 11 81) (.n 18 (.s
  4 18) (.n 23 (.s 1 22) (.n 26 (.s 4 22) (.n 7 (.n 6 (.s 1 6) (.n 98 (.n 76 (.s 22 76) (.n 99 (.s
  1 98) (.s 23 76) (.n 44 (.s 22 22) (.s 18 26) (.g 5 44 5))) (.g 13 13 5)) (.s 6 92) (.g 5 13 8))
  (.g 8 13 6)) (.s 7 11) (.g 7 7 8)) (.g 5 26 5)) (.g 8 23 5)) (.g 13 18 5)))) (.s 11 11) (.g 22
  22 5)) (.s 2 9) (.g 5 9 8)) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 96 (.s 6 90) (.n 9 (.n 99
  (.s 9 90) (.s 3 96) (.g 8 11 8)) (.s 2 7) (.g 5 9 8)) (.g 5 11 8)) (.g 7 7 8)) (.s 3 3) (.g 6 8
  8)) (.g 3 11 8)))) (.s 2 90) (.g 5 5 8)) (.n 36 (.n 37 (.s 1 36) (.n 35 (.s 1 35) (.s 2 35) (.n
  3 (.s 1 3) (.n 6 (.n 34 (.n 7 (.s 1 6) (.n 10 (.s 4 6) (.s 3 7) (.n 68 (.s 34 34) (.n 70 (.s 34
  36) (.s 2 68) (.g 10 10 5)) (.g 8 10 5))) (.g 7 35 5)) (.s 3 34) (.g 8 34 5)) (.s 3 3) (.g 6 6
  8)) (.n 39 (.n 40 (.s 1 39) (.n 38 (.s 1 38) (.s 2 38) (.g 3 5 3)) (.g 5 5 3)) (.s 2 37) (.g 3
  39 5)))) (.g 5 37 5)) (.n 34 (.n 38 (.s 4 34) (.s 2 36) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n
  33 (.s 1 33) (.s 3 33) (.n 9 (.n 10 (.s 1 9) (.s 3 7) (.n 68 (.s 34 34) (.n 32 (.n 66 (.s 32 34)
  (.s 2 66) (.g 8 8 5)) (.s 32 36) (.g 10 32 5)) (.g 8 10 5))) (.s 2 7) (.g 9 33 5))) (.g 5 7 8))
  (.s 3 3) (.g 6 6 8)) (.g 3 5 3))) (.s 2 34) (.g 8 34 5)) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n
  10 (.s 4 6) (.s 3 7) (.n 34 (.n 68 (.s 34 34) (.n 65 (.n 66 (.s 1 65) (.s 2 66) (.g 8 8 5)) (.s
  3 65) (.g 5 10 5)) (.g 8 10 5)) (.n 32 (.n 68 (.n 100 (.s 32 68) (.n 66 (.n 98 (.s 32 66) (.s 2
  98) (.g 8 10 8)) (.s 34 66) (.g 8 8 5)) (.g 10 10 8)) (.s 34 34) (.g 8 10 5)) (.s 2 32) (.g 10
  32 5)) (.g 8 34 5))) (.g 5 7 8)) (.s 3 3) (.g 6 36 5)) (.g 3 3 3)))

def tree12_104_52 : Tree :=
  .n 26 (.n 6 (.n 12 (.s 6 6) (.n 10 (.s 4 6) (.s 2 10) (.n 30 (.s 4 26) (.n 28 (.n 32 (.s 4 28)
  (.s 2 30) (.n 14 (.s 14 14) (.s 2 12) (.g 8 14 1))) (.s 2 28) (.g 8 10 1)) (.g 10 10 1))) (.g 1
  1 1)) (.n 12 (.n 7 (.n 3 (.s 3 4) (.s 3 3) (.n 14 (.s 7 7) (.n 16 (.s 4 12) (.s 2 14) (.g 3 3
  1)) (.g 1 3 1))) (.n 13 (.s 13 13) (.s 6 7) (.n 24 (.s 12 12) (.n 31 (.n 19 (.s 12 19) (.n 14
  (.s 12 14) (.s 7 7) (.n 38 (.s 12 26) (.s 19 19) (.g 14 14 1))) (.g 1 8 1)) (.s 7 24) (.g 8 13
  1)) (.g 1 13 1))) (.n 24 (.s 12 12) (.n 30 (.s 4 26) (.s 6 24) (.n 48 (.n 96 (.s 48 48) (.n 72
  (.n 94 (.n 84 (.s 12 72) (.n 82 (.s 12 82) (.s 2 82) (.g 1 1 8)) (.g 7 7 7)) (.s 2 94) (.g 7 7
  8)) (.s 24 72) (.g 1 1 7)) (.g 8 8 8)) (.s 24 24) (.g 8 30 1))) (.g 7 7 1))) (.s 6 6) (.g 1 1
  1)) (.n 22 (.s 4 22) (.n 24 (.n 12 (.s 12 12) (.n 20 (.s 4 20) (.s 2 20) (.n 50 (.s 24 26) (.n
  38 (.n 62 (.s 24 38) (.s 12 50) (.g 1 1 6)) (.s 12 38) (.g 8 20 1)) (.g 20 20 1))) (.g 1 1 1))
  (.s 2 22) (.g 6 8 1)) (.g 6 6 1))) (.n 6 (.n 12 (.s 6 6) (.n 10 (.s 4 6) (.s 2 10) (.n 28 (.n 14
  (.s 14 14) (.s 2 12) (.n 38 (.n 32 (.s 4 28) (.n 34 (.s 4 34) (.s 2 32) (.g 10 14 1)) (.g 8 14
  1)) (.s 12 26) (.g 14 14 1))) (.s 2 26) (.g 8 10 1))) (.g 1 1 1)) (.n 12 (.n 24 (.s 12 12) (.s 2
  24) (.n 13 (.n 3 (.n 7 (.s 3 4) (.n 19 (.n 9 (.s 3 9) (.s 2 7) (.n 5 (.n 28 (.n 32 (.s 4 28) (.s
  6 26) (.n 14 (.s 5 14) (.s 7 7) (.g 8 14 1))) (.s 2 26) (.g 9 9 1)) (.s 2 5) (.g 5 9 1))) (.s 7
  19) (.g 1 8 1)) (.g 7 7 1)) (.s 3 3) (.n 32 (.n 16 (.s 4 12) (.n 19 (.s 13 19) (.n 14 (.n 7 (.s
  7 7) (.s 7 19) (.g 7 7 1)) (.s 2 14) (.g 1 3 1)) (.g 1 8 1)) (.g 3 3 1)) (.s 6 26) (.g 1 1 3)))
  (.s 13 13) (.g 1 13 1))) (.s 6 6) (.g 1 1 1)) (.n 24 (.n 12 (.s 12 12) (.n 28 (.s 4 24) (.s 2
  26) (.n 10 (.n 14 (.s 4 10) (.s 2 12) (.n 52 (.n 76 (.s 24 52) (.n 74 (.n 88 (.n 22 (.s 22 52)
  (.n 44 (.s 44 44) (.s 22 22) (.g 6 28 1)) (.g 6 6 1)) (.s 12 76) (.g 14 14 6)) (.s 2 74) (.g 6 8
  6)) (.g 8 8 6)) (.s 26 26) (.g 14 28 1))) (.s 2 10) (.g 8 10 1))) (.g 1 1 1)) (.s 2 24) (.g 6 8
  1))) (.g 8 8 1)

def tree12_104_53 : Tree :=
  .n 5 (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 89 (.s 5 89) (.n 3 (.n 51 (.s 3 48) (.n 53 (.s 5 48) (.s
  2 51) (.n 97 (.s 3 94) (.n 99 (.s 5 94) (.s 2 97) (.n 8 (.s 3 5) (.s 2 6) (.n 96 (.s 48 48) (.n
  7 (.n 90 (.n 14 (.s 7 7) (.n 101 (.s 7 94) (.n 91 (.s 1 90) (.s 2 89) (.n 43 (.s 5 43) (.n 12
  (.s 5 7) (.s 2 10) (.n 98 (.n 41 (.s 7 41) (.s 2 41) (.n 85 (.s 5 85) (.n 11 (.n 18 (.s 7 11)
  (.n 9 (.n 39 (.s 9 39) (.n 42 (.s 42 48) (.s 42 43) (.n 86 (.n 83 (.s 3 83) (.s 2 83) (.n 24 (.s
  24 24) (.s 6 18) (.n 50 (.s 48 50) (.s 39 50) (.n 102 (.n 103 (.s 1 102) (.s 2 101) (.n 21 (.n
  59 (.s 11 48) (.n 27 (.s 21 27) (.n 13 (.n 35 (.s 13 35) (.n 37 (.s 11 37) (.s 2 35) (.n 26 (.s
  5 21) (.s 26 59) (.g 26 37 4))) (.g 8 35 4)) (.s 13 14) (.g 13 42 4)) (.g 24 27 4)) (.g 4 59 4))
  (.s 18 21) (.g 21 42 4))) (.s 6 96) (.g 12 50 4))))) (.s 10 86) (.g 4 42 4))) (.g 12 39 4)) (.s
  9 9) (.g 4 9 4)) (.g 18 41 4)) (.s 11 85) (.g 4 11 8)) (.g 4 41 4))) (.s 2 96) (.g 12 46 4)))
  (.g 8 43 4))) (.g 8 53 4)) (.g 14 45 4)) (.s 6 90) (.g 4 46 4)) (.s 7 89) (.g 7 8 8)) (.g 8 8
  8)))) (.g 4 53 4))) (.g 4 51 4)) (.s 3 3) (.g 3 3 4)) (.g 4 45 4)) (.g 10 45 4)) (.g 6 49 4))
  (.n 3 (.n 10 (.n 9 (.s 1 9) (.n 7 (.s 3 7) (.s 2 5) (.n 84 (.s 10 84) (.s 9 84) (.g 7 7 7))) (.g
  9 46 4)) (.s 5 5) (.g 10 45 4)) (.s 2 3) (.g 3 3 4)) (.g 4 5 4)

def tree12_104_54 : Tree :=
  .n 6 (.n 5 (.s 1 5) (.n 54 (.s 6 48) (.n 27 (.n 3 (.s 3 3) (.s 2 3) (.n 12 (.s 6 6) (.n 7 (.s 1
  6) (.s 2 5) (.n 17 (.n 21 (.s 6 21) (.n 16 (.s 1 16) (.s 5 16) (.g 3 16 3)) (.g 3 21 7)) (.s 5
  12) (.g 7 17 7))) (.g 3 12 3))) (.s 27 27) (.g 27 27 4)) (.g 4 10 4)) (.g 4 5 4)) (.n 8 (.n 9
  (.s 1 8) (.n 7 (.s 1 7) (.s 2 7) (.n 12 (.n 20 (.s 8 12) (.n 60 (.s 12 48) (.n 27 (.n 54 (.s 27
  27) (.s 6 54) (.g 4 10 4)) (.s 20 27) (.g 27 27 4)) (.g 10 10 4)) (.g 4 20 7)) (.s 6 6) (.g 12
  12 7))) (.g 9 45 4)) (.s 2 6) (.g 4 10 8)) (.n 24 (.s 24 24) (.n 11 (.n 12 (.s 1 11) (.s 12 12)
  (.n 22 (.s 11 11) (.s 2 22) (.g 12 22 6))) (.n 9 (.n 8 (.s 1 8) (.n 3 (.n 12 (.s 3 9) (.s 12 12)
  (.n 22 (.n 58 (.n 80 (.s 22 58) (.n 91 (.n 82 (.s 9 82) (.s 2 80) (.g 10 12 6)) (.s 11 80) (.g 6
  45 4)) (.g 10 10 6)) (.s 11 47) (.g 6 12 4)) (.s 2 22) (.g 12 22 6))) (.s 3 8) (.g 3 6 4)) (.g 4
  10 8)) (.s 2 9) (.g 9 45 4)) (.n 23 (.n 96 (.s 48 48) (.n 72 (.n 95 (.s 23 72) (.n 93 (.n 70 (.s
  23 70) (.n 68 (.n 91 (.s 23 68) (.n 5 (.n 44 (.n 89 (.n 28 (.s 5 23) (.n 43 (.s 1 43) (.n 17 (.s
  17 72) (.n 30 (.n 60 (.s 30 30) (.s 17 43) (.g 10 10 4)) (.s 2 28) (.g 4 30 6)) (.g 17 17 6))
  (.g 11 43 4)) (.g 6 28 6)) (.s 2 89) (.g 4 45 4)) (.s 44 47) (.g 10 44 4)) (.s 5 91) (.g 4 5 4))
  (.g 6 45 4)) (.s 2 68) (.g 4 4 6)) (.g 4 6 6)) (.s 2 93) (.g 4 49 4)) (.g 6 49 4)) (.s 24 72)
  (.g 6 6 6)) (.g 11 45 4)) (.s 23 24) (.g 11 23 6))) (.g 10 24 6))

def tree12_104_55 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 3 (.n 38 (.s 10 38) (.s 9 38)
  (.n 7 (.s 3 7) (.s 2 5) (.n 13 (.s 3 10) (.n 20 (.s 10 10) (.n 8 (.n 27 (.n 16 (.s 8 8) (.n 17
  (.s 10 17) (.n 12 (.n 18 (.s 8 10) (.s 2 16) (.n 36 (.s 12 36) (.s 16 20) (.g 18 36 4))) (.s 5
  12) (.g 12 12 7)) (.g 7 17 7)) (.g 16 38 4)) (.s 20 27) (.g 27 27 4)) (.s 5 8) (.g 7 7 8)) (.g 4
  20 7)) (.g 11 13 7)))) (.s 2 3) (.g 4 11 3))) (.g 9 45 4)) (.g 4 5 4)) (.n 5 (.n 7 (.n 8 (.s 1
  7) (.s 2 8) (.n 6 (.s 1 5) (.n 96 (.s 48 48) (.n 12 (.s 5 7) (.s 2 10) (.n 3 (.n 41 (.s 7 41)
  (.s 6 41) (.n 53 (.s 5 48) (.s 6 47) (.n 17 (.n 16 (.s 1 16) (.s 6 10) (.n 20 (.s 3 17) (.s 10
  10) (.n 34 (.s 17 17) (.n 13 (.n 68 (.n 85 (.s 17 68) (.n 38 (.n 76 (.s 38 38) (.n 9 (.n 81 (.s
  13 68) (.s 34 47) (.n 29 (.s 9 29) (.s 29 47) (.g 12 29 4))) (.s 9 76) (.g 4 9 4)) (.g 16 20 4))
  (.s 38 47) (.g 16 38 4)) (.g 4 41 4)) (.s 34 34) (.g 8 20 4)) (.s 13 34) (.g 13 41 4)) (.g 20 34
  4)))) (.n 27 (.n 20 (.s 7 20) (.s 10 10) (.n 34 (.s 7 27) (.s 17 17) (.g 20 34 4))) (.s 10 17)
  (.g 27 27 4)) (.n 98 (.n 50 (.s 48 50) (.n 97 (.s 1 97) (.s 47 50) (.g 4 53 4)) (.g 4 50 4)) (.s
  2 96) (.g 17 41 4))))) (.s 3 3) (.g 3 12 3))) (.g 8 8 8)) (.g 6 8 8))) (.n 9 (.n 8 (.s 1 8) (.s
  2 8) (.n 96 (.s 48 48) (.n 89 (.n 14 (.s 5 9) (.s 7 7) (.n 98 (.s 9 89) (.s 2 96) (.g 4 14 8)))
  (.s 7 89) (.g 4 45 4)) (.g 8 8 8))) (.s 2 7) (.g 9 45 4)) (.n 8 (.n 12 (.n 20 (.s 8 12) (.s 10
  10) (.g 4 20 7)) (.s 2 10) (.g 12 12 7)) (.s 2 8) (.g 7 7 8))) (.s 5 5) (.g 4 5 4))
  tree12_104_54

def tree12_104_56 : Tree :=
  .n 89 (.n 92 (.s 3 89) (.n 86 (.s 3 86) (.s 6 86) (.n 23 (.s 1 22) (.n 90 (.s 1 89) (.s 2 90)
  (.n 25 (.s 3 22) (.s 2 23) (.g 25 25 4))) (.g 23 23 4))) (.g 26 26 4)) (.n 91 (.n 92 (.s 1 91)
  (.n 19 (.s 3 19) (.s 19 70) (.n 94 (.s 3 91) (.s 2 92) (.n 35 (.n 90 (.s 1 90) (.s 2 90) (.n 46
  (.n 25 (.s 3 22) (.n 27 (.n 50 (.n 28 (.s 1 27) (.n 85 (.s 35 50) (.n 7 (.n 68 (.s 22 46) (.s 2
  68) (.n 14 (.s 7 7) (.s 14 14) (.g 14 14 4))) (.s 7 85) (.g 7 47 4)) (.g 19 26 4)) (.g 26 28 4))
  (.s 25 25) (.g 4 50 4)) (.s 2 25) (.g 27 27 4)) (.g 25 25 4)) (.s 24 46) (.g 4 46 4))) (.s 35
  35) (.g 19 35 4)))) (.g 26 26 4)) (.s 2 89) (.g 4 47 4)) (.n 23 (.s 1 22) (.n 45 (.s 3 45) (.n
  21 (.s 1 21) (.s 2 21) (.n 25 (.s 3 22) (.s 2 23) (.n 69 (.n 90 (.n 91 (.s 1 90) (.n 51 (.s 3
  48) (.s 6 45) (.n 68 (.s 1 68) (.s 2 68) (.n 72 (.s 3 69) (.s 2 70) (.n 11 (.s 11 11) (.n 93 (.s
  3 90) (.s 2 91) (.n 5 (.n 27 (.s 5 22) (.n 16 (.n 8 (.s 3 5) (.s 2 6) (.n 9 (.n 7 (.s 7 9) (.n
  14 (.s 5 9) (.s 7 7) (.g 14 14 4)) (.g 4 7 4)) (.s 2 9) (.g 4 9 8))) (.s 11 16) (.g 16 16 4))
  (.g 26 27 4)) (.s 5 6) (.n 8 (.n 9 (.s 1 8) (.s 2 9) (.g 9 9 5)) (.s 2 6) (.g 4 5 8)))) (.g 11
  21 4))))) (.g 4 47 4)) (.s 45 45) (.g 25 25 4)) (.s 24 45) (.g 4 25 4)))) (.g 4 45 4)) (.g 23 26
  4))

def tree12_104_57 : Tree :=
  .n 60 (.s 12 48) (.n 84 (.n 36 (.s 12 36) (.s 24 36) (.n 6 (.s 6 6) (.n 3 (.n 66 (.n 18 (.s 18
  48) (.s 6 18) (.n 62 (.n 54 (.s 12 54) (.s 6 54) (.n 5 (.n 7 (.s 5 7) (.n 8 (.s 3 5) (.s 2 6)
  (.n 96 (.s 12 84) (.n 94 (.n 95 (.s 1 94) (.n 88 (.n 76 (.s 12 76) (.n 52 (.n 9 (.s 3 9) (.s 2
  7) (.n 53 (.s 1 52) (.s 7 53) (.g 4 9 4))) (.s 24 52) (.g 4 8 4)) (.g 18 18 4)) (.s 7 88) (.g 4
  4 8)) (.g 8 47 4)) (.s 2 94) (.g 18 36 4)) (.g 8 8 8))) (.g 7 7 4)) (.n 7 (.n 10 (.s 3 7) (.s 5
  5) (.g 4 10 4)) (.s 2 5) (.g 7 7 4)) (.n 58 (.n 50 (.s 12 50) (.n 10 (.s 10 48) (.s 10 50) (.g 4
  10 4)) (.g 5 5 4)) (.s 2 58) (.g 4 4 5)))) (.s 2 60) (.g 4 18 4))) (.s 6 60) (.g 4 22 4)) (.s 3
  3) (.g 3 3 3)) (.n 72 (.s 12 72) (.n 70 (.n 82 (.s 12 70) (.n 80 (.n 68 (.s 12 68) (.n 66 (.n 96
  (.s 12 84) (.s 24 72) (.n 14 (.s 14 66) (.s 14 68) (.g 14 22 6))) (.s 2 66) (.g 4 22 4)) (.g 6
  22 4)) (.s 2 80) (.g 4 36 4)) (.g 6 36 4)) (.s 2 70) (.g 4 6 6)) (.g 6 6 6)))) (.s 24 60) (.g 22
  22 4)) (.n 7 (.n 5 (.s 5 7) (.n 3 (.n 10 (.s 3 7) (.s 5 5) (.g 10 10 4)) (.s 2 3) (.g 3 4 4))
  (.g 5 5 5)) (.n 5 (.n 10 (.s 5 5) (.n 3 (.n 8 (.s 3 5) (.s 2 8) (.n 96 (.s 48 48) (.n 9 (.s 3 9)
  (.s 2 7) (.n 98 (.n 103 (.s 5 98) (.s 7 96) (.g 4 9 9)) (.s 2 96) (.g 9 9 8))) (.g 8 8 8))) (.s
  3 7) (.g 3 4 4)) (.g 10 10 4)) (.s 2 5) (.g 5 5 5)) (.n 13 (.s 1 12) (.n 96 (.s 48 48) (.n 94
  (.n 11 (.s 1 11) (.s 2 11) (.n 98 (.n 99 (.s 1 98) (.n 3 (.n 91 (.s 3 91) (.n 5 (.n 78 (.n 10
  (.s 5 5) (.n 81 (.s 3 78) (.s 10 81) (.g 4 7 7)) (.g 10 10 4)) (.s 13 78) (.g 4 4 7)) (.s 5 91)
  (.g 5 5 5)) (.g 4 47 4)) (.s 3 96) (.g 3 4 4)) (.g 7 22 7)) (.s 2 96) (.g 11 47 4))) (.s 2 94)
  (.g 7 47 4)) (.g 4 22 7)) (.g 7 13 4)))

def tree12_104_58 : Tree :=
  .n 90 (.n 91 (.s 1 90) (.n 89 (.s 1 89) (.s 2 89) (.n 45 (.s 3 45) (.n 93 (.s 3 90) (.s 2 91)
  (.n 6 (.s 3 3) (.n 49 (.s 1 48) (.n 51 (.s 3 48) (.s 2 49) (.n 42 (.s 42 48) (.s 42 49) (.n 86
  (.n 94 (.n 95 (.s 1 94) (.n 43 (.s 43 43) (.s 2 43) (.n 87 (.s 1 86) (.n 5 (.n 10 (.s 5 5) (.n
  99 (.s 5 94) (.n 7 (.n 41 (.s 7 41) (.n 85 (.s 1 85) (.s 2 85) (.n 8 (.s 1 7) (.s 2 6) (.n 96
  (.s 48 48) (.n 9 (.n 103 (.s 9 94) (.n 11 (.n 37 (.s 11 37) (.n 66 (.n 33 (.s 33 33) (.n 23 (.n
  46 (.s 23 23) (.s 41 46) (.n 98 (.n 97 (.s 1 97) (.s 2 95) (.n 14 (.s 3 11) (.s 10 14) (.g 14 43
  4))) (.s 2 96) (.g 12 46 4))) (.s 10 23) (.g 4 23 4)) (.g 12 33 4)) (.s 37 66) (.g 4 22 4)) (.g
  8 37 4)) (.s 11 92) (.g 11 42 4)) (.g 12 51 4)) (.s 9 87) (.g 4 9 8)) (.g 4 12 8)))) (.g 12 41
  4)) (.s 7 92) (.g 4 7 4)) (.g 12 47 4)) (.g 10 43 4)) (.s 5 87) (.g 5 22 4)) (.g 4 43 4))) (.g 4
  51 4)) (.s 2 92) (.g 12 42 4)) (.s 6 86) (.g 4 42 4)))) (.g 4 49 4)) (.g 6 47 4))) (.g 4 45 4)))
  (.g 4 47 4)) (.s 2 90) (.n 46 (.n 23 (.s 23 23) (.n 25 (.n 28 (.s 3 25) (.n 5 (.n 64 (.n 94 (.s
  46 48) (.s 2 92) (.n 6 (.s 1 5) (.n 32 (.s 32 32) (.n 50 (.s 25 25) (.n 38 (.n 27 (.n 42 (.n 74
  (.n 84 (.s 38 46) (.n 15 (.s 15 27) (.n 99 (.s 25 74) (.s 15 84) (.g 12 47 4)) (.g 12 15 4)) (.g
  22 22 4)) (.s 24 50) (.g 12 22 4)) (.s 42 50) (.g 12 42 4)) (.s 23 27) (.g 27 27 4)) (.s 6 32)
  (.g 12 38 4)) (.g 4 50 4)) (.g 22 32 4)) (.g 12 22 6))) (.s 28 64) (.g 12 12 4)) (.s 5 23) (.g 5
  22 4)) (.g 22 28 4)) (.s 2 23) (.g 25 25 4)) (.g 4 23 4)) (.s 46 46) (.g 4 46 4))

def tree12_104_59 : Tree :=
  .n 3 (.n 92 (.n 91 (.s 1 91) (.n 89 (.s 3 89) (.s 2 89) (.n 45 (.s 3 45) (.n 93 (.s 1 92) (.s 2
  91) (.n 6 (.s 3 3) (.n 49 (.s 1 48) (.n 46 (.s 46 46) (.s 45 46) (.n 90 (.n 98 (.n 51 (.s 3 48)
  (.s 2 49) (.n 95 (.s 3 92) (.n 8 (.s 8 90) (.s 2 6) (.n 96 (.s 48 48) (.n 5 (.n 103 (.s 5 98)
  (.n 7 (.n 41 (.s 7 41) (.n 97 (.s 1 97) (.s 2 95) (.n 35 (.n 10 (.s 3 7) (.n 53 (.s 5 48) (.n 13
  (.s 13 35) (.n 31 (.n 66 (.s 31 35) (.s 13 53) (.g 4 22 4)) (.s 10 31) (.g 22 31 4)) (.g 4 13
  8)) (.g 4 53 4)) (.g 10 47 4)) (.s 6 35) (.g 22 35 4))) (.g 8 41 4)) (.s 7 96) (.g 4 7 4)) (.g
  12 51 4)) (.s 5 91) (.g 5 22 4)) (.g 4 12 8))) (.g 4 51 4))) (.s 49 49) (.g 12 46 4)) (.s 45 45)
  (.g 4 46 4))) (.g 4 49 4)) (.g 6 47 4))) (.g 4 45 4))) (.g 4 47 4)) tree12_104_58 (.n 26 (.n 23
  (.s 3 23) (.n 74 (.s 26 48) (.n 25 (.s 1 25) (.s 2 23) (.n 27 (.s 1 26) (.n 51 (.s 3 48) (.s 23
  51) (.n 29 (.s 3 26) (.s 2 27) (.n 98 (.n 50 (.s 48 50) (.s 23 27) (.n 6 (.s 3 3) (.n 8 (.n 5
  (.s 3 5) (.n 7 (.s 1 7) (.s 2 5) (.g 4 7 4)) (.g 5 5 4)) (.s 2 6) (.g 4 8 8)) (.g 4 6 4))) (.s
  24 74) (.g 29 29 4)))) (.g 25 27 4))) (.g 12 22 4)) (.g 4 23 4)) (.s 2 24) (.g 26 26 4))) (.n 5
  (.n 6 (.s 1 5) (.s 3 3) (.n 21 (.n 26 (.s 5 21) (.s 2 24) (.n 27 (.s 21 27) (.s 3 24) (.n 8 (.n
  56 (.s 8 48) (.n 58 (.n 66 (.s 8 58) (.n 79 (.s 21 58) (.n 68 (.n 76 (.s 8 68) (.s 3 76) (.g 4
  12 6)) (.s 2 66) (.g 6 22 4)) (.g 12 27 4)) (.g 4 22 4)) (.s 2 56) (.g 6 12 4)) (.g 4 12 4)) (.n
  10 (.s 5 5) (.s 2 8) (.n 96 (.s 48 48) (.n 72 (.n 93 (.s 21 72) (.s 3 93) (.g 6 47 4)) (.s 24
  72) (.g 6 26 4)) (.g 10 26 6))) (.n 96 (.s 48 48) (.n 72 (.n 93 (.s 21 72) (.s 3 93) (.g 6 47
  4)) (.s 24 72) (.g 6 26 4)) (.g 4 12 8))))) (.s 3 21) (.g 6 21 4))) (.s 2 3) (.g 5 22 4)) (.g 3
  4 4)

def tree12_104_60 : Tree :=
  .n 67 (.n 66 (.s 1 66) (.n 64 (.n 3 (.s 3 64) (.n 68 (.s 1 67) (.s 2 66) (.n 16 (.s 16 48) (.n
  63 (.s 1 63) (.s 3 63) (.n 19 (.s 19 48) (.s 3 16) (.g 4 19 4))) (.g 12 16 4))) (.g 3 4 4)) (.s
  2 64) (.g 12 12 4)) (.g 4 22 4)) (.n 91 (.n 25 (.n 66 (.s 25 66) (.n 64 (.n 26 (.s 1 25) (.s 2
  24) (.n 92 (.s 1 91) (.n 90 (.s 1 90) (.s 2 90) (.n 46 (.n 65 (.s 1 64) (.s 2 65) (.n 21 (.s 21
  25) (.n 3 (.n 88 (.s 3 88) (.s 21 67) (.g 22 26 4)) (.s 3 21) (.g 3 4 4)) (.g 4 21 4))) (.s 46
  46) (.g 4 46 4))) (.g 26 26 4))) (.s 2 64) (.g 12 12 4)) (.g 4 22 4)) (.n 49 (.s 1 48) (.s 24
  25) (.n 92 (.s 1 91) (.s 25 67) (.n 26 (.n 74 (.s 26 48) (.n 99 (.n 8 (.s 8 91) (.n 66 (.n 40
  (.s 26 40) (.n 64 (.n 65 (.s 1 64) (.s 2 65) (.n 13 (.s 13 13) (.n 5 (.n 21 (.s 5 21) (.s 8 13)
  (.g 4 21 4)) (.s 5 8) (.g 4 5 4)) (.g 12 13 4))) (.s 24 40) (.g 12 12 4)) (.g 12 40 4)) (.s 8
  66) (.g 4 22 4)) (.g 4 8 8)) (.s 25 74) (.g 12 47 4)) (.g 12 22 4)) (.s 2 24) (.g 26 26 4))))
  (.n 69 (.n 90 (.s 1 90) (.n 66 (.n 3 (.s 3 66) (.n 64 (.n 92 (.s 1 91) (.s 2 90) (.n 5 (.s 5 64)
  (.s 2 3) (.g 5 47 4))) (.s 3 64) (.g 12 12 4)) (.g 3 4 4)) (.s 24 66) (.g 4 22 4)) (.g 25 25 4))
  (.s 2 67) (.g 4 25 4))) (.s 24 67) (.g 4 47 4)) tree12_104_59

def tree12_104_61 : Tree :=
  .n 46 (.n 92 (.s 46 46) (.n 94 (.s 46 48) (.s 2 92) (.n 10 (.s 5 5) (.n 21 (.n 27 (.s 21 27) (.n
  25 (.s 21 25) (.s 2 25) (.n 69 (.s 21 48) (.s 27 69) (.g 4 25 4))) (.g 27 27 4)) (.n 27 (.n 23
  (.s 23 23) (.s 2 21) (.n 71 (.n 68 (.s 3 68) (.n 72 (.s 1 71) (.n 19 (.s 19 27) (.s 2 19) (.n 78
  (.n 82 (.n 7 (.s 7 71) (.n 75 (.s 3 75) (.s 7 68) (.n 11 (.s 11 71) (.s 10 11) (.g 11 24 4)))
  (.g 7 47 4)) (.s 10 72) (.g 19 23 4)) (.s 6 72) (.g 19 19 4))) (.g 8 24 4)) (.g 4 24 4)) (.s 21
  71) (.g 8 23 4))) (.s 6 21) (.g 27 27 4)) (.n 82 (.n 85 (.s 3 82) (.n 7 (.n 79 (.s 3 79) (.s 6
  79) (.n 83 (.s 1 82) (.s 2 83) (.n 39 (.s 7 39) (.n 33 (.n 15 (.s 15 33) (.n 30 (.s 3 30) (.s 15
  15) (.g 24 30 4)) (.g 15 24 4)) (.s 6 33) (.g 21 33 4)) (.g 4 39 4)))) (.s 7 85) (.g 7 47 4))
  (.g 21 24 4)) (.s 10 82) (.g 21 21 4))) (.g 4 10 8))) (.g 4 8 8)) (.n 92 (.n 91 (.s 1 91) (.n 45
  (.s 3 45) (.s 45 46) (.n 89 (.s 3 89) (.s 2 89) (.g 4 45 4))) (.g 4 47 4)) (.s 46 46) (.g 4 8
  8)) (.n 90 (.n 94 (.n 91 (.s 1 90) (.n 95 (.s 1 94) (.n 85 (.s 5 85) (.s 6 85) (.n 89 (.s 1 89)
  (.s 2 89) (.n 45 (.s 3 45) (.n 93 (.s 1 93) (.s 2 91) (.n 49 (.s 1 48) (.n 97 (.s 3 94) (.s 2
  95) (.n 10 (.s 5 5) (.n 43 (.s 5 43) (.s 2 43) (.n 87 (.s 3 87) (.n 9 (.n 14 (.s 5 9) (.n 7 (.n
  41 (.s 7 41) (.n 51 (.s 3 48) (.s 2 49) (.n 99 (.s 5 94) (.n 42 (.s 42 48) (.s 42 45) (.n 86 (.n
  12 (.s 3 9) (.s 2 10) (.n 39 (.s 9 39) (.s 2 39) (.n 83 (.s 3 83) (.n 13 (.n 81 (.s 5 81) (.s 2
  81) (.n 16 (.s 3 13) (.s 2 14) (.n 102 (.n 101 (.s 1 101) (.s 2 99) (.n 22 (.s 9 13) (.n 57 (.s
  9 48) (.n 19 (.n 29 (.s 19 29) (.n 15 (.n 33 (.s 15 33) (.n 38 (.s 19 19) (.s 38 45) (.n 23 (.n
  35 (.s 13 35) (.s 2 33) (.n 26 (.s 3 23) (.s 26 57) (.g 26 35 4))) (.s 6 23) (.g 23 38 4))) (.g
  8 33 4)) (.s 14 15) (.g 15 42 4)) (.g 12 29 4)) (.s 19 22) (.g 19 42 4)) (.g 4 57 4)) (.g 22 39
  4))) (.s 6 96) (.g 16 46 4)))) (.s 13 83) (.g 4 13 8)) (.g 4 39 4)))) (.s 10 86) (.g 4 42 4)))
  (.g 8 51 4))) (.g 4 41 4)) (.s 7 7) (.g 7 46 4)) (.g 14 43 4)) (.s 9 87) (.g 4 9 8)) (.g 4 43
  4))) (.g 10 47 4))) (.g 4 49 4))) (.g 4 45 4)))) (.g 8 47 4)) (.g 4 47 4)) (.s 2 94) (.g 8 46
  4)) (.s 6 90) (.g 4 46 4))

def tree12_104_62 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 49 (.s 1 48) (.n 98 (.n 50 (.s 48 50) (.n 99 (.s
  1 98) (.s 49 50) (.n 25 (.n 7 (.s 1 6) (.n 12 (.s 6 6) (.n 9 (.n 42 (.s 6 42) (.s 7 42) (.n 96
  (.s 48 48) (.n 19 (.s 6 19) (.s 7 12) (.n 93 (.n 87 (.s 6 87) (.n 102 (.s 9 93) (.n 104 (.s 6
  98) (.s 2 102) (.n 8 (.s 1 8) (.n 79 (.n 88 (.s 9 79) (.s 8 88) (.g 24 24 4)) (.s 8 79) (.g 5 24
  5)) (.g 5 19 8))) (.g 5 47 5)) (.g 5 42 4)) (.s 3 93) (.g 19 24 5))) (.g 4 42 5))) (.s 2 7) (.g
  4 5 9)) (.g 12 47 4)) (.g 5 24 7)) (.s 25 25) (.g 24 25 5))) (.g 5 5 4)) (.s 49 49) (.g 24 24
  5)) (.g 4 5 4))) (.g 3 4 4)) (.n 3 (.n 96 (.s 48 48) (.n 5 (.n 8 (.s 3 5) (.s 2 6)
  tree12_104_61) (.n 91 (.n 94 (.s 3 91) (.s 2 94) (.n 7 (.n 8 (.s 1 7) (.s 2 6) (.n 10 (.s 3 7)
  (.s 5 5) (.g 4 10 8))) (.s 2 5) (.g 7 47 4))) (.s 5 91) (.g 4 47 4)) (.n 98 (.n 102 (.n 49 (.s 1
  48) (.n 101 (.s 1 101) (.n 51 (.s 3 48) (.s 2 49) (.n 95 (.s 3 95) (.s 6 95) (.g 4 51 4))) (.g 4
  47 5)) (.g 4 5 4)) (.s 6 96) (.g 5 47 5)) (.s 2 96) (.g 24 24 5))) (.n 8 (.n 9 (.s 1 8) (.n 7
  (.s 1 7) (.s 2 7) (.n 49 (.s 1 48) (.n 51 (.s 3 48) (.s 2 49) (.g 4 7 4)) (.g 7 49 4))) (.g 9 47
  4)) (.s 2 6) (.g 8 8 8))) (.s 3 3) (.g 3 4 4)) (.n 90 (.n 91 (.s 1 90) (.n 93 (.n 3 (.s 3 90)
  (.n 88 (.n 89 (.s 1 88) (.s 2 89) (.n 5 (.s 5 88) (.s 2 3) (.g 5 24 6))) (.s 3 88) (.g 24 24 4))
  (.g 3 4 4)) (.s 2 91) (.g 6 47 4)) (.g 4 47 4)) (.n 88 (.n 3 (.n 91 (.s 3 88) (.n 45 (.s 3 45)
  (.s 45 45) (.n 89 (.s 1 88) (.s 2 89) (.g 4 45 4))) (.g 4 47 4)) (.n 93 (.n 5 (.s 5 88) (.s 2 3)
  (.n 92 (.s 1 92) (.s 2 90) (.g 5 47 4))) (.s 3 90) (.g 6 47 4)) (.g 3 4 4)) (.s 2 88) (.g 24 24
  4)) (.g 6 24 6))

def tree12_104_63 : Tree :=
  .n 1 (.n 47 (.s 1 47) (.n 49 (.s 1 48) (.s 2 47) (.n 45 (.n 93 (.s 45 48) (.n 46 (.s 1 45) (.s
  46 47) (.n 3 (.s 3 45) (.n 90 (.s 45 45) (.s 3 90) (.g 4 46 4)) (.g 3 3 4))) (.g 4 49 4)) (.s 2
  45) (.n 94 (.n 93 (.s 1 93) (.n 46 (.s 46 48) (.s 46 47) (.n 95 (.s 1 94) (.s 2 93)
  tree12_104_53)) (.g 4 49 4)) (.s 47 47) tree12_104_55))) (.n 24 (.s 24 24) (.n 22 (.n 26 (.s 22
  26) (.s 2 24) (.n 70 (.s 22 48) (.n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.s 12 12) (.n 5 (.s 1 5)
  (.s 2 3) (.n 67 (.n 66 (.s 1 66) (.n 64 (.n 58 (.s 6 58) (.n 56 (.n 60 (.n 57 (.s 1 56) (.n 59
  (.s 1 59) (.s 2 57) (.g 4 5 5)) (.g 5 12 4)) (.s 2 58) (.g 5 5 5)) (.s 2 56) (.g 4 12 4)) (.g 4
  4 5)) (.s 2 64) (.g 12 12 4)) (.g 4 12 5)) (.s 3 67) (.g 5 12 5)))) (.g 3 4 4)) (.n 3
  tree12_104_56 (.s 3 3) (.g 3 4 4)) (.n 68 (.n 90 (.s 22 68) (.n 92 (.n 91 (.s 1 91) (.n 93 (.s 1
  92) (.s 2 91) (.g 6 47 4)) (.g 4 47 4)) (.s 2 90) (.g 26 26 4)) (.g 4 26 6)) (.s 2 68) (.g 4 4
  6))) (.g 4 26 4))) (.s 2 22) (.n 12 tree12_104_57 (.s 12 12) tree12_104_60)) tree12_104_62)) (.s
  1 1) (.n 12 (.n 3 (.n 15 (.s 3 12) (.n 45 (.s 3 45) (.n 60 (.s 12 48) (.s 15 45) (.n 5 (.n 10
  (.s 5 5) (.n 25 (.n 17 (.s 5 12) (.s 2 15) (.n 6 (.s 3 3) (.n 28 (.s 3 25) (.n 8 (.s 3 5) (.s 2
  6) (.n 22 (.s 3 22) (.s 6 22) (.g 4 8 1))) (.g 1 17 1)) (.g 1 6 1))) (.s 10 15) (.g 25 25 1))
  (.g 10 10 4)) (.n 10 (.n 7 (.s 3 7) (.s 2 5) (.n 13 (.s 3 10) (.s 2 13) (.g 7 13 4))) (.s 5 5)
  (.g 10 10 4)) (.g 5 5 5))) (.g 1 4 4)) (.g 1 4 1)) (.n 6 (.s 6 6) (.s 3 3) (.n 5 (.n 17 (.s 5
  12) (.n 15 (.n 20 (.s 5 15) (.s 3 17) (.g 4 6 1)) (.s 2 15) (.g 1 4 1)) (.g 1 6 1)) (.s 2 3) (.n
  60 (.s 12 48) (.n 57 (.n 45 (.s 12 45) (.n 15 (.n 42 (.s 15 42) (.s 3 42) (.g 1 1 4)) (.s 15 45)
  (.g 1 4 1)) (.g 1 4 4)) (.s 3 57) (.g 1 6 5)) (.g 4 6 5)))) (.n 36 (.s 12 36) (.n 18 (.n 34 (.n
  14 (.s 14 34) (.n 16 (.s 16 18) (.s 2 14) (.g 3 3 1)) (.g 1 3 1)) (.s 2 34) (.g 1 3 3)) (.s 18
  18) (.g 4 4 1)) (.g 3 3 3))) (.n 24 (.s 24 24) (.s 12 12) (.n 10 (.n 38 (.s 10 38) (.n 58 (.s 10
  48) (.n 20 (.s 10 10) (.s 20 38) (.n 6 (.n 42 (.s 6 42) (.n 54 (.s 6 48) (.s 12 42) (.g 20 24
  1)) (.g 1 1 4)) (.s 6 6) (.g 4 6 1))) (.g 24 24 1)) (.g 4 24 1)) (.s 2 10) (.g 4 10 1))) (.g 1 1
  1))

def tree12_104_64 : Tree :=
  .n 41 (.s 5 41) (.n 43 (.s 3 43) (.s 2 41) (.n 91 (.s 3 91) (.n 51 (.s 5 46) (.s 41 51) (.n 7
  (.n 99 (.s 1 98) (.n 87 (.s 7 87) (.n 89 (.s 5 89) (.s 2 87) (.n 93 (.s 1 93) (.s 2 91) (.n 10
  (.s 3 7) (.n 101 (.s 3 98) (.s 2 99) (.n 11 (.n 18 (.s 7 11) (.n 57 (.s 11 46) (.n 9 (.n 12 (.s
  1 11) (.s 2 10) (.n 37 (.s 9 37) (.n 39 (.s 7 39) (.s 2 37) (.n 22 (.s 11 11) (.n 35 (.s 11 35)
  (.s 2 35) (.n 26 (.n 79 (.n 17 (.s 9 17) (.n 88 (.s 9 79) (.n 23 (.s 3 23) (.s 6 17) (.n 86 (.s
  7 79) (.s 2 86) (.g 23 23 4))) (.g 4 4 8)) (.g 4 17 8)) (.s 22 57) (.g 4 35 4)) (.s 22 26) (.g
  26 35 4))) (.g 22 39 4))) (.g 12 37 4))) (.s 9 9) (.g 4 9 8)) (.g 4 57 4)) (.g 18 43 4)) (.s 11
  41) (.g 11 50 4))) (.g 10 43 4)))) (.g 4 43 4)) (.g 8 51 4)) (.s 7 41) (.g 4 7 4))) (.g 8 43
  4))) (.n 89 (.s 5 89) (.n 91 (.s 3 91) (.s 2 89) (.n 10 (.s 5 5) (.n 43 (.s 3 43) (.n 47 (.s 1
  46) (.n 95 (.s 1 94) (.s 6 89) (.n 99 (.s 1 98) (.s 10 89) (.n 9 (.n 14 (.s 5 9) (.n 7 (.n 49
  (.s 3 46) (.s 2 47) (.n 97 (.s 1 96) (.n 103 (.s 5 98) (.s 6 97) (.n 12 (.s 3 9) (.s 2 10) (.n
  39 (.s 7 39) (.n 13 (.n 22 (.s 9 13) (.n 37 (.s 9 37) (.s 2 37) (.n 26 (.s 13 13) (.s 22 26) (.g
  26 37 4))) (.g 22 41 4)) (.s 13 39) (.g 13 50 4)) (.g 12 39 4)))) (.g 8 49 4))) (.s 7 7) (.g 4 7
  8)) (.g 14 41 4)) (.s 9 43) (.g 9 50 4)))) (.g 4 47 4)) (.g 8 43 4)) (.g 10 41 4))) (.g 8 41 4))

def tree12_104_65 : Tree :=
  .n 43 (.n 86 (.s 43 43) (.n 90 (.s 43 47) (.n 38 (.s 5 38) (.s 38 48) (.n 45 (.s 43 45) (.s 45
  45) (.n 89 (.s 1 88) (.n 93 (.s 1 92) (.n 41 (.s 41 47) (.s 41 48) (.n 85 (.s 3 85) (.n 87 (.s 1
  87) (.s 2 85) (.n 9 (.n 56 (.s 9 47) (.n 91 (.s 1 91) (.s 2 89) (.n 7 (.n 10 (.s 1 9) (.n 95 (.s
  1 95) (.s 2 93) (.n 14 (.s 5 9) (.n 99 (.s 3 96) (.s 6 93) (.n 18 (.s 9 9) (.n 12 (.s 3 9) (.s 2
  10) (.n 100 (.n 97 (.s 1 96) (.n 11 (.n 34 (.s 9 34) (.s 14 34) (.n 79 (.s 9 79) (.s 6 79) (.n
  54 (.s 7 47) (.s 2 52) (.n 16 (.s 5 11) (.s 2 14) (.n 68 (.n 101 (.s 1 100) (.n 21 (.s 21 47)
  (.n 25 (.s 25 43) (.n 23 (.n 31 (.n 60 (.n 78 (.s 31 47) (.n 13 (.s 13 47) (.n 102 (.n 103 (.s 1
  102) (.s 2 101) (.n 22 (.s 1 22) (.s 22 56) (.g 22 41 4))) (.s 13 89) (.g 8 54 4)) (.g 13 34 4))
  (.g 4 34 4)) (.s 25 60) (.g 4 16 4)) (.s 6 25) (.g 8 31 4)) (.s 2 21) (.g 16 23 4)) (.g 25 34
  4)) (.g 21 34 4)) (.g 16 45 4)) (.s 18 68) (.g 12 16 4)))))) (.s 11 86) (.g 4 11 8)) (.g 12 45
  4)) (.s 6 94) (.g 8 12 8))) (.g 18 41 4))) (.g 14 41 4))) (.g 10 41 4)) (.s 7 86) (.g 4 7 8)))
  (.g 8 8 4)) (.s 9 85) (.g 9 38 4))) (.g 4 41 4))) (.g 8 45 4)) (.g 4 45 4)))) (.g 4 46 4)) (.g 4
  42 4)) (.n 86 (.n 41 (.s 41 47) (.s 2 41) (.n 85 (.s 1 85) (.n 89 (.s 1 88) (.n 45 (.s 45 47)
  (.s 2 43) (.n 93 (.s 1 92) (.n 49 (.s 47 49) (.s 6 43) (.n 97 (.s 1 96) (.n 91 (.s 1 91) (.s 2
  89) (.n 9 (.n 10 (.s 1 9) (.n 56 (.s 9 47) (.n 95 (.s 1 95) (.s 2 93) (.n 13 (.n 83 (.s 3 83)
  (.s 2 83) (.n 39 (.s 39 47) (.n 99 (.s 3 96) (.s 2 97) (.n 55 (.n 12 (.s 1 12) (.s 2 10) (.n 31
  (.s 31 55) (.n 38 (.s 9 38) (.s 10 38) (.n 21 (.n 26 (.s 5 21) (.s 26 26) (.n 33 (.s 33 55) (.s
  2 31) (.g 26 33 4))) (.s 10 21) (.g 21 38 4))) (.g 12 31 4))) (.s 39 55) (.g 4 55 4))) (.g 4 39
  4))) (.s 13 43) (.g 13 42 4))) (.g 8 8 4)) (.g 10 41 4)) (.s 9 43) (.g 9 42 4))) (.g 8 49 4)))
  (.g 8 45 4))) (.g 8 41 4)) (.g 4 41 4))) (.s 43 43) (.g 4 42 4)) (.n 87 (.s 1 87) (.n 91 (.s 1
  91) (.n 89 (.s 1 88) (.s 2 87) (.n 45 (.s 45 47) (.n 93 (.s 1 92) (.s 2 91) (.n 49 (.s 47 49)
  (.s 45 49) (.g 4 49 4))) (.g 4 45 4))) (.g 8 43 4)) (.g 4 43 4))

def tree12_104_66 : Tree :=
  .n 43 (.n 51 (.s 43 51) (.n 42 (.s 1 42) (.s 6 42) (.n 86 (.s 43 43) (.n 88 (.n 92 (.n 53 (.s 43
  53) (.s 2 51) (.n 97 (.s 1 96) (.n 101 (.s 5 96) (.n 11 (.n 99 (.s 3 96) (.s 2 97) (.n 15 (.n 38
  (.s 5 38) (.s 38 48) (.n 45 (.s 43 45) (.s 2 45) (.n 10 (.s 1 10) (.n 14 (.s 1 14) (.n 89 (.s 1
  88) (.n 91 (.s 1 91) (.s 2 89) (.n 12 (.s 1 11) (.s 2 10) (.n 39 (.n 55 (.s 39 55) (.n 82 (.s 39
  43) (.n 54 (.s 11 43) (.s 6 48) (.n 102 (.n 103 (.s 1 102) (.s 2 101) (.n 19 (.n 18 (.s 1 18)
  (.n 64 (.n 25 (.s 25 39) (.n 16 (.s 1 15) (.s 2 14) (.n 35 (.n 34 (.s 1 34) (.s 14 34) (.n 29
  (.s 29 35) (.s 18 29) (.g 29 34 4))) (.s 10 25) (.g 16 35 4))) (.g 25 38 4)) (.s 18 64) (.g 12
  12 4)) (.g 18 45 4)) (.s 19 82) (.g 4 19 8))) (.s 47 55) (.g 8 54 4))) (.g 4 38 4)) (.g 4 55 4))
  (.s 39 47) (.g 12 39 4)))) (.g 4 45 4)) (.g 14 45 4)) (.g 10 45 4)))) (.s 15 86) (.g 4 15 8)))
  (.s 11 86) (.g 4 11 8)) (.g 8 53 4)) (.g 4 53 4))) (.s 6 86) (.g 4 8 8)) (.s 2 86) (.g 4 4 8))
  (.g 4 42 4))) (.g 4 51 4)) (.n 90 (.n 91 (.s 1 90) (.s 43 48) (.n 45 (.s 45 45) (.s 2 43) (.n 10
  (.s 5 5) (.n 89 (.s 1 89) (.n 93 (.s 1 93) (.n 99 (.s 3 96) (.s 6 93) (.n 15 (.n 14 (.s 1 14)
  (.n 7 (.n 16 (.s 1 15) (.s 2 14) (.n 101 (.s 5 96) (.n 103 (.s 7 96) (.s 2 101) (.n 18 (.s 3 15)
  (.n 30 (.s 15 15) (.s 18 30) (.n 25 (.n 33 (.n 66 (.s 33 33) (.s 18 48) (.n 22 (.s 3 22) (.n 26
  (.s 1 25) (.s 22 26) (.n 37 (.n 70 (.s 33 37) (.s 22 48) (.g 4 26 4)) (.s 6 37) (.g 26 37 4)))
  (.g 4 22 4))) (.s 10 33) (.g 30 33 4)) (.s 18 25) (.g 25 30 4))) (.g 18 45 4))) (.g 16 45 4)))
  (.s 7 7) (.g 4 7 8)) (.g 14 45 4)) (.n 9 (.n 13 (.n 12 (.s 1 12) (.s 2 10) (.n 104 (.n 97 (.s 1
  96) (.n 52 (.s 52 52) (.n 103 (.s 1 103) (.s 6 97) (.n 17 (.n 18 (.s 1 17) (.n 26 (.s 9 17) (.s
  26 26) (.n 33 (.n 37 (.n 70 (.s 33 37) (.s 18 52) (.g 4 26 4)) (.s 6 37) (.g 26 37 4)) (.s 10
  33) (.g 26 33 4))) (.g 18 45 4)) (.s 2 15) (.g 17 46 4))) (.g 4 8 4)) (.g 12 45 4)) (.s 15 89)
  (.g 12 12 8))) (.s 2 13) (.g 13 46 4)) (.s 6 9) (.g 9 46 4)) (.g 4 15 8))) (.g 8 45 4)) (.g 4 45
  4)) (.g 10 45 4)))) (.s 43 47) (.g 4 46 4)) (.n 12 (.n 7 (.s 5 7) (.n 9 (.s 3 9) (.s 2 7) (.g 9
  46 4)) (.g 7 8 8)) (.s 6 6) (.g 12 43 4))

def tree12_104_67 : Tree :=
  .n 19 (.n 14 (.s 5 14) (.n 7 (.n 16 (.s 3 16) (.s 2 14) (.n 103 (.s 7 96) (.n 20 (.s 1 19) (.s 6
  14) (.n 24 (.s 5 19) (.s 10 14) (.n 77 (.s 19 77) (.s 14 77) (.n 12 (.s 5 7) (.s 2 10) (.n 39
  (.n 34 (.s 5 34) (.s 14 34) (.n 78 (.s 39 39) (.n 25 (.n 64 (.s 25 39) (.s 14 64) (.g 4 20 4))
  (.s 25 78) (.g 12 25 4)) (.g 4 34 4))) (.n 33 (.n 52 (.s 19 33) (.s 39 52) (.g 4 8 4)) (.s 6 33)
  (.g 4 33 4)) (.n 22 (.s 3 19) (.n 26 (.s 7 19) (.s 22 26) (.n 70 (.n 35 (.s 35 35) (.n 13 (.n 57
  (.s 13 57) (.s 22 35) (.g 4 57 4)) (.s 13 22) (.g 13 24 4)) (.g 26 35 4)) (.s 22 48) (.g 4 26
  4))) (.g 22 39 4))))))) (.g 16 47 4))) (.s 7 7) (.g 7 46 4)) (.g 14 47 4)) (.n 13 (.n 17 (.n 14
  (.s 1 13) (.n 7 (.n 12 (.s 1 12) (.s 2 10) (.n 99 (.s 3 96) (.n 16 (.s 1 16) (.s 2 14) (.n 72
  (.n 103 (.s 7 96) (.n 20 (.s 3 17) (.s 6 14) (.n 80 (.n 24 (.s 7 17) (.s 10 14) (.n 29 (.n 84
  (.n 81 (.s 1 80) (.s 10 81) (.n 43 (.s 29 43) (.s 43 48) (.n 18 (.s 1 17) (.n 87 (.s 3 84) (.n
  37 (.n 68 (.n 30 (.s 1 29) (.s 18 30) (.n 31 (.s 31 37) (.n 74 (.s 37 37) (.n 49 (.n 56 (.s 7
  49) (.s 18 56) (.g 4 12 4)) (.s 18 31) (.g 4 49 4)) (.g 4 30 4)) (.g 30 31 4))) (.s 19 68) (.g 4
  24 4)) (.s 18 19) (.g 4 37 4)) (.g 4 43 4)) (.g 18 43 4)))) (.s 19 84) (.g 20 24 4)) (.s 10 19)
  (.g 24 29 4))) (.s 19 80) (.g 20 20 4))) (.g 16 47 4)) (.s 19 72) (.g 16 16 4))) (.g 12 47 4)))
  (.s 7 7) (.g 7 46 4)) (.g 14 47 4)) (.s 2 17) (.g 4 17 8)) (.s 6 13) (.g 4 13 8)) (.n 38 (.n 42
  (.n 45 (.s 3 42) (.n 90 (.n 52 (.s 38 52) (.n 7 (.n 14 (.s 7 7) (.n 49 (.s 7 42) (.n 34 (.n 63
  (.n 17 (.s 17 17) (.n 15 (.n 78 (.s 15 63) (.s 17 78) (.g 19 19 4)) (.s 2 15) (.g 15 46 4)) (.g
  4 17 8)) (.s 14 49) (.g 4 19 4)) (.s 14 34) (.g 19 34 4)) (.g 4 49 4)) (.g 14 47 4)) (.s 7 45)
  (.g 7 46 4)) (.g 4 8 4)) (.s 45 45) (.g 4 46 4)) (.g 8 45 4)) (.s 6 42) (.g 19 42 4)) (.s 10 38)
  (.g 19 38 4))

def tree12_104_68 : Tree :=
  .n 20 (.n 70 (.s 20 50) (.n 68 (.n 72 (.n 52 (.s 20 52) (.n 22 (.s 22 50) (.s 22 48) (.n 104 (.n
  84 (.s 20 84) (.n 86 (.n 66 (.s 20 66) (.n 18 (.s 18 50) (.s 18 48) (.n 100 (.s 50 50) (.s 48
  52) (.g 18 22 6))) (.g 4 22 4)) (.s 2 84) (.g 4 22 6)) (.g 22 22 4)) (.s 52 52) (.g 22 22 6)))
  (.g 6 6 4)) (.s 2 70) (.g 6 6 6)) (.s 2 68) (.g 4 4 6)) (.g 4 6 6)) (.n 68 (.n 10 (.s 5 5) (.s
  10 10) (.n 18 (.s 18 50) (.s 2 18) (.n 96 (.n 28 (.s 28 68) (.s 20 28) (.n 46 (.s 46 50) (.s 2
  46) (.n 8 (.n 76 (.s 8 68) (.n 88 (.s 8 88) (.n 78 (.n 86 (.s 8 78) (.s 2 86) (.g 18 28 4)) (.s
  2 76) (.g 10 28 4)) (.g 10 18 6)) (.g 18 18 4)) (.n 56 (.n 12 (.s 12 56) (.s 8 12) (.n 100 (.s
  50 50) (.n 52 (.n 16 (.s 16 52) (.s 8 8) (.n 102 (.s 50 52) (.s 2 100) (.g 16 46 4))) (.s 48 52)
  (.g 6 6 4)) (.g 12 28 6))) (.s 8 48) (.g 6 10 4)) (.n 100 (.s 50 50) (.n 52 (.n 102 (.s 50 52)
  (.s 2 100) (.g 4 18 8)) (.s 48 52) (.g 4 8 4)) (.g 10 10 8))))) (.s 48 48) (.g 18 18 6)))) (.s
  20 48) (.g 4 4 6)) (.n 100 (.s 50 50) (.n 52 (.n 102 (.s 50 52) (.s 2 100) (.n 11 (.n 22 (.s 11
  11) (.n 26 (.s 26 26) (.s 22 26) (.n 16 (.s 5 11) (.n 38 (.n 84 (.n 90 (.s 38 52) (.n 42 (.s 42
  42) (.s 42 48) (.g 20 42 4)) (.g 4 26 6)) (.s 16 84) (.g 4 20 6)) (.s 16 22) (.g 4 38 6)) (.g 16
  26 6))) (.g 20 22 6)) (.n 9 (.n 22 (.n 31 (.s 9 22) (.n 72 (.s 22 50) (.n 42 (.n 36 (.n 84 (.s
  42 42) (.n 86 (.s 36 50) (.s 2 84) (.g 6 20 6)) (.g 4 20 6)) (.s 36 36) (.g 6 36 6)) (.s 11 31)
  (.g 20 42 4)) (.g 6 6 6)) (.g 31 31 4)) (.s 11 11) (.g 20 22 6)) (.s 2 9) (.g 6 6 9)) (.n 55 (.s
  5 50) (.n 57 (.s 5 52) (.s 2 55) (.g 6 11 4)) (.g 4 11 4)))) (.s 48 52) (.g 6 6 4)) (.g 20 20
  6))

def tree12_104_69 : Tree :=
  .n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 5) (.n 6 (.s 3 3) (.n 54 (.n 51 (.s 3 51) (.n 11 (.s 3
  8) (.s 2 9) (.n 55 (.s 1 54) (.n 46 (.s 8 46) (.s 2 46) (.n 57 (.s 3 54) (.s 2 55) (.n 10 (.n 13
  (.s 3 10) (.n 18 (.s 8 10) (.s 5 13) (.n 99 (.n 100 (.s 1 99) (.n 95 (.n 85 (.s 10 85) (.n 92
  (.s 3 92) (.n 76 (.n 90 (.n 84 (.s 8 76) (.n 93 (.s 3 90) (.s 9 84) (.g 7 46 4)) (.g 7 7 7)) (.s
  2 90) (.g 4 46 4)) (.s 9 76) (.g 18 18 4)) (.g 4 18 7)) (.g 4 11 7)) (.s 5 95) (.g 7 18 7)) (.g
  7 53 4)) (.s 48 51) (.g 11 18 7))) (.g 4 13 4)) (.s 5 5) (.g 7 10 4)))) (.g 4 11 4))) (.g 4 7
  4)) (.s 6 48) (.g 7 7 4)) (.g 6 7 4))) (.g 4 9 4)) (.n 6 (.s 3 3) (.s 2 6) (.n 7 (.n 50 (.n 10
  (.s 3 7) (.s 2 8) (.n 56 (.n 43 (.s 7 43) (.s 5 43) (.n 17 (.n 16 (.s 1 16) (.s 8 8) (.n 24 (.s
  7 17) (.s 24 24) (.n 100 (.s 50 50) (.n 92 (.n 89 (.s 3 89) (.n 93 (.s 1 92) (.n 87 (.n 88 (.s 1
  87) (.s 5 88) (.g 24 24 4)) (.s 2 87) (.g 4 43 4)) (.g 10 43 4)) (.g 6 43 4)) (.s 8 92) (.g 16
  16 6)) (.g 16 24 6)))) (.n 9 (.n 25 (.s 25 25) (.s 8 17) (.n 12 (.s 3 9) (.s 5 12) (.n 65 (.s 9
  56) (.s 17 48) (.n 13 (.n 15 (.n 69 (.s 13 56) (.n 71 (.s 15 56) (.s 2 69) (.g 6 25 4)) (.g 4 25
  4)) (.s 2 15) (.g 10 15 4)) (.s 5 8) (.g 12 13 4))))) (.s 8 9) (.g 4 9 4)) (.n 63 (.s 7 56) (.n
  61 (.n 68 (.s 7 61) (.s 5 63) (.g 4 4 6)) (.s 2 61) (.g 4 17 4)) (.g 6 17 4)))) (.s 8 48) (.g 6
  10 4))) (.s 2 48) (.g 4 6 4)) (.s 2 5) (.g 6 7 4))) (.n 96 (.n 97 (.s 1 96) (.n 95 (.s 1 95) (.s
  2 95) (.n 7 (.n 99 (.s 3 96) (.s 2 97) (.n 6 (.s 1 6) (.n 11 (.n 10 (.s 1 10) (.s 5 5) (.n 103
  (.s 7 96) (.s 6 97) (.g 10 53 4))) (.s 5 6) (.g 4 11 8)) (.g 6 53 4))) (.s 2 5) (.g 7 8 8))) (.g
  4 53 4)) (.s 48 48) (.g 8 8 8))

def tree12_104_70 : Tree :=
  .n 5 (.n 6 (.s 1 5) (.n 3 (.n 8 (.s 3 5) (.s 2 6) (.n 96 (.n 46 (.n 92 (.s 46 46) (.n 50 (.s 46
  50) (.s 2 48) (.n 94 (.n 98 (.n 52 (.s 46 52) tree12_104_64 (.g 4 8 4)) (.s 6 92) (.g 8 50 4))
  (.s 2 92) (.g 4 50 4))) (.g 4 8 8)) (.s 2 46) (.n 47 (.n 52 (.s 5 47) (.n 94 (.s 47 47) (.n 88
  (.n 92 (.n 42 (.s 5 42) (.s 6 42) tree12_104_65) (.s 2 92) (.g 4 8 8)) (.s 6 88) (.g 4 4 8)) (.g
  8 46 4)) (.g 4 8 4)) (.n 94 (.n 95 (.s 1 94) (.s 47 48) tree12_104_66) (.s 47 47) (.g 8 46 4))
  (.n 91 (.s 5 91) (.n 95 (.s 1 95) (.n 93 (.s 3 93) (.s 2 91) (.n 97 (.s 1 96) (.s 2 95) (.n 10
  (.s 5 5) (.n 101 (.s 5 96) (.s 6 95) tree12_104_67) (.g 10 47 4)))) (.g 8 47 4)) (.g 4 47 4))))
  (.s 48 48) (.g 8 8 8))) (.s 3 3) (.n 46 (.n 47 (.s 1 46) (.n 41 (.s 5 41) (.s 6 41) (.n 8 (.n 38
  (.s 8 38) (.n 36 (.n 85 (.n 37 (.s 1 36) (.n 84 (.s 1 84) (.s 37 47) (.g 3 41 4)) (.g 3 4 3))
  (.s 38 47) (.g 4 41 4)) (.s 2 36) (.g 3 3 3)) (.g 4 4 3)) (.s 2 6) (.g 3 8 3))) (.g 3 4 4)) (.s
  2 46) (.g 3 3 4))) (.n 50 tree12_104_68 (.s 2 48) (.g 4 6 4))) (.n 3 (.n 53 (.n 50 (.s 3 50) (.s
  2 48) (.n 6 (.s 3 3) (.n 54 (.s 1 53) (.s 6 48) (.n 7 (.n 10 (.s 3 7) (.s 5 5) (.g 4 10 4)) (.s
  2 5) (.g 7 7 4))) (.g 4 6 4))) (.s 5 48) tree12_104_69) (.s 2 3) (.n 46 (.n 47 (.s 1 46) (.n 45
  (.s 1 45) (.s 2 45) (.n 6 (.n 12 (.s 6 6) (.n 36 (.n 37 (.s 1 36) (.n 7 (.s 1 6) (.s 2 5) (.n 84
  (.n 40 (.s 6 40) (.n 38 (.s 38 46) (.s 2 38) (.g 4 4 3)) (.g 3 7 3)) (.s 37 47) (.g 7 7 7))) (.g
  3 4 3)) (.s 12 36) (.g 3 3 3)) (.g 3 12 3)) (.n 11 (.n 12 (.s 1 11) (.s 6 6) (.g 3 12 3)) (.s 5
  6) (.g 4 11 3)) (.n 49 (.n 50 (.s 1 49) (.s 2 48) (.g 4 6 4)) (.s 2 47) (.g 3 6 4)))) (.g 3 4
  4)) (.s 2 46) (.g 3 3 4))) (.n 50 (.n 49 (.s 1 49) (.n 51 (.s 1 50) (.s 2 49) (.n 96 (.n 95 (.s
  1 95) (.n 46 (.s 46 50) (.s 2 46) (.n 100 (.s 50 50) (.n 97 (.s 1 96) (.s 2 95) (.n 52 (.n 53
  (.s 1 52) (.n 42 (.n 101 (.n 43 (.s 1 42) (.n 59 (.s 42 59) (.n 91 (.n 11 (.n 90 (.s 1 90) (.n
  102 (.s 1 101) (.s 2 100) (.n 31 (.s 11 31) (.s 31 59) (.g 31 31 4))) (.g 4 46 4)) (.s 11 48)
  (.g 11 46 4)) (.s 43 48) (.g 5 46 4)) (.g 4 5 5)) (.g 4 43 5)) (.s 48 53) (.g 5 46 5)) (.s 42
  53) (.g 5 42 5)) (.g 4 53 4)) (.s 48 52) (.g 5 52 4))) (.g 4 46 5))) (.g 4 51 4)) (.s 48 48) (.g
  5 51 4))) (.g 4 5 4)) (.s 2 48) (.g 5 5 4))

def tree12_104_71 : Tree :=
  .n 4 (.n 8 (.s 4 4) (.n 10 (.n 6 (.s 4 6) (.s 2 6) (.n 80 tree12_104_36 (.n 72 (.n 82 (.s 10 72)
  (.s 2 80) (.n 16 (.n 88 (.s 16 72) (.s 8 80) (.n 14 (.s 4 10) (.n 7 (.n 11 (.s 4 7) (.n 12 (.s 4
  12) (.s 2 12) (.n 1 (.n 78 (.n 94 (.s 16 78) (.s 14 80) (.n 17 (.s 1 16) (.n 3 (.s 1 3) (.s 3 8)
  (.n 25 (.n 31 (.n 26 (.s 1 25) (.n 32 (.s 1 31) (.n 52 (.n 48 (.s 4 48) (.s 32 48) (.g 6 12 3))
  (.s 26 26) (.g 6 52 3)) (.g 32 32 3)) (.g 26 26 3)) (.s 14 17) (.g 3 31 6)) (.s 8 17) (.g 3 25
  6))) (.g 17 17 6))) (.s 2 78) (.g 6 12 6)) (.s 1 1) (.g 1 1 1))) (.g 11 11 6)) (.s 7 7) (.g 6 6
  7)) (.g 14 14 6))) (.s 8 8) (.g 6 16 6))) (.s 8 72) (.g 6 6 6)) (.n 14 (.s 4 10) tree12_104_37
  (.g 6 14 6)))) (.s 2 8) tree12_104_49) (.n 1 (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3)
  tree12_104_50) tree12_104_51) (.s 1 1) tree12_104_52)) (.s 2 2) (.n 48 tree12_104_63 (.n 1
  tree12_104_70 (.s 1 1) (.n 10 (.n 60 (.n 50 (.s 10 50) (.s 2 48) (.n 5 (.s 5 5) (.n 20 (.s 10
  10) (.n 15 (.n 18 (.n 45 (.s 15 45) (.n 9 (.s 9 9) (.n 36 (.s 18 18) (.s 9 36) (.g 4 36 1)) (.g
  1 9 4)) (.g 1 4 4)) (.s 2 18) (.g 4 4 1)) (.s 5 15) (.g 1 4 1)) (.g 20 20 1)) (.g 5 5 4))) (.n
  12 (.n 24 (.s 12 12) (.s 24 24) (.n 58 (.n 46 (.s 12 46) (.s 2 46) (.n 5 (.s 5 5) (.n 3 (.n 7
  (.s 3 7) (.s 2 5) (.g 7 7 1)) (.s 2 3) (.g 3 3 4)) (.g 1 5 4))) (.s 2 58) (.g 24 24 1))) (.s 12
  48) (.g 1 1 1)) (.n 46 (.n 5 (.s 5 5) (.n 3 (.n 7 (.s 3 7) (.s 2 5) (.n 43 (.s 3 43) (.s 5 43)
  (.g 7 43 1))) (.s 2 3) (.n 36 (.s 10 36) (.n 12 (.n 34 (.s 12 34) (.s 2 34) (.g 1 3 3)) (.s 12
  36) (.g 1 1 1)) (.g 3 3 3))) (.g 5 5 5)) (.s 2 46) (.g 4 46 1))) (.n 12 (.n 24 (.s 12 12) (.s 24
  24) (.n 38 (.n 58 (.n 50 (.s 12 38) (.s 2 48) (.n 20 (.s 20 38) (.s 10 10) (.g 20 20 1))) (.s 10
  48) (.g 24 24 1)) (.s 10 38) (.g 4 24 1))) (.s 2 10) (.g 1 1 1)) (.n 24 (.n 12 (.s 12 12) (.n 60
  (.n 30 (.s 30 30) (.n 18 (.n 42 (.s 18 24) (.s 12 30) (.g 1 1 4)) (.s 12 18) (.g 4 4 1)) (.g 10
  10 1)) (.s 12 48) (.g 10 10 4)) (.g 1 1 1)) (.s 24 24) (.g 4 10 1)))) (.g 4 4 4))

def tree12_104_72 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 20 (.s 10 10) (.n 38 (.s 10 28) (.n 8 (.s 8 28) (.s 8 12) (.n 32 (.n 96
  (.n 18 (.s 10 18) (.s 18 20) (.n 40 (.n 4 (.s 4 24) (.n 22 (.s 10 22) (.n 46 (.s 10 36) (.n 84
  (.n 26 (.s 10 26) (.s 4 22) (.n 1 (.n 64 (.s 24 40) (.n 68 (.s 28 40) (.s 4 64) (.n 6 (.n 3 (.s
  3 3) (.n 90 (.s 6 84) (.n 86 (.s 10 86) (.s 4 86) (.n 7 (.s 1 6) (.s 3 4) (.g 8 8 7))) (.g 2 68
  2)) (.g 3 3 2)) (.s 6 6) (.g 2 6 6))) (.g 18 26 2)) (.s 1 4) (.g 8 8 1))) (.s 38 46) (.g 2 2 8))
  (.g 8 18 2)) (.g 18 22 2)) (.g 2 18 4)) (.s 20 20) (.g 2 18 2))) (.s 48 48) (.g 8 8 8)) (.s 12
  20) (.g 8 32 2))) (.g 2 38 2)) (.g 20 20 2)) (.g 5 5 5)) (.n 5 (.n 20 (.n 38 (.n 58 (.s 20 38)
  (.s 10 48) (.n 19 (.s 5 19) (.n 29 (.s 5 24) (.s 10 19) (.n 9 (.n 11 (.s 9 11) (.n 8 (.s 8 20)
  (.s 8 11) (.n 1 (.n 21 (.s 1 20) (.s 10 11) (.n 43 (.s 5 38) (.n 62 (.s 24 38) (.s 19 43) (.g 21
  21 2)) (.g 2 21 2))) (.s 1 10) (.g 1 8 2))) (.g 11 29 2)) (.s 9 10) (.g 9 29 2))) (.g 19 19 2)))
  (.s 10 38) (.g 2 38 2)) (.s 10 10) (.g 20 20 2)) (.s 5 5) (.g 5 5 5)) (.n 4 (.s 4 24) (.n 52 (.s
  24 28) (.s 4 48) (.n 16 (.n 20 (.s 16 20) (.n 32 (.s 16 16) (.s 12 20) (.g 2 10 2)) (.g 20 20
  2)) (.s 4 12) (.g 16 16 2))) (.g 10 10 4))

def tree12_104_73 : Tree :=
  .n 36 (.n 60 (.s 24 36) (.s 12 48) (.n 28 tree12_104_72 (.n 20 (.n 16 (.s 16 20) (.s 12 16) (.n
  96 (.n 40 (.s 20 20) (.s 12 28) (.n 76 (.s 20 76) (.s 28 48) (.g 16 40 2))) (.s 48 48) (.g 16 60
  2))) (.s 20 28) (.g 20 20 2)) (.n 6 (.n 3 (.s 3 3) (.n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4
  12) (.n 1 (.n 52 (.n 76 (.s 24 52) (.n 38 (.n 44 (.s 6 38) (.s 4 44) (.n 80 (.n 7 (.s 1 6) (.s 3
  4) (.n 79 (.s 1 79) (.s 3 76) (.g 2 7 7))) (.s 4 76) (.g 16 44 2))) (.s 38 38) (.g 2 16 2)) (.g
  28 28 2)) (.s 4 48) (.g 16 16 2)) (.s 1 3) (.g 2 16 1))) (.g 4 4 2)) (.n 4 (.n 20 (.s 4 20) (.s
  8 12) (.g 20 20 2)) (.s 4 4) (.g 4 4 2)) (.n 96 (.n 30 (.s 6 24) (.n 90 (.s 6 90) (.n 42 (.s 6
  36) (.s 12 30) (.n 102 (.s 6 96) (.s 12 90) (.n 1 (.n 5 (.s 1 5) (.n 7 (.s 1 6) (.s 5 7) (.n 25
  (.s 1 24) (.s 5 25) (.g 7 25 7))) (.g 2 8 5)) (.n 4 (.n 20 (.s 4 20) (.n 32 (.s 4 32) (.s 12 20)
  (.g 8 32 2)) (.g 2 20 2)) (.s 1 3) (.g 4 4 2)) (.g 8 42 1)))) (.g 2 8 8)) (.g 2 8 2)) (.s 48 48)
  (.g 8 8 8))) (.g 2 28 3)) (.s 6 6) (.g 2 6 2)))) (.s 12 36) (.n 4 (.n 8 (.s 4 4) (.n 20 (.s 4
  20) (.s 8 12) (.n 60 (.n 56 (.s 4 56) (.s 8 48) (.n 16 (.n 96 (.n 92 (.s 4 92) (.n 40 (.s 16 24)
  (.s 8 40) (.n 80 (.s 16 80) (.s 12 80) (.g 20 40 2))) (.g 36 36 2)) (.s 48 48) (.g 20 56 2)) (.s
  8 8) (.g 16 20 2))) (.s 12 48) (.g 20 20 2))) (.g 8 8 2)) (.n 8 (.n 16 (.s 8 8) (.s 4 12) (.n 52
  (.n 60 (.s 8 52) (.s 12 48) (.n 96 (.n 72 (.s 24 72) (.n 76 (.s 24 52) (.s 4 72) (.n 28 (.s 24
  28) (.n 20 (.n 40 (.s 20 20) (.s 12 28) (.g 16 40 2)) (.s 20 28) (.g 20 20 2)) (.g 28 28 2)))
  (.g 16 36 2)) (.s 48 48) (.g 16 60 2))) (.s 4 48) (.g 16 16 2))) (.s 4 4) (.g 8 8 2)) (.n 60 (.n
  14 (.n 28 (.s 14 14) (.n 46 (.s 14 46) (.n 92 (.n 78 (.s 14 78) (.n 74 (.s 14 60) (.s 28 46) (.n
  30 (.s 30 30) (.s 30 48) (.g 4 30 4))) (.g 2 36 4)) (.s 46 46) (.g 36 36 2)) (.g 2 4 4)) (.g 4 4
  2)) (.n 26 (.n 28 (.n 34 (.s 26 34) (.s 14 34) (.n 56 (.s 28 28) (.n 88 (.s 28 60) (.n 8 (.n 76
  (.n 32 (.s 8 24) (.s 32 56) (.n 104 (.s 28 76) (.s 48 56) (.g 32 32 4))) (.s 12 76) (.g 2 34 4))
  (.s 8 48) (.g 8 8 2)) (.g 34 34 2)) (.g 2 34 2))) (.s 14 14) (.g 4 4 2)) (.s 12 14) (.g 2 4 2))
  (.g 2 14 2)) (.s 12 48) (.g 4 36 2)))

def tree12_104_74 : Tree :=
  .n 26 (.n 52 (.s 26 26) (.n 60 (.s 26 34) (.n 8 (.s 8 26) (.s 8 52) (.n 30 (.n 96 (.n 4 (.s 4
  26) (.s 4 48) (.n 50 (.s 24 26) (.n 54 (.s 24 30) (.n 10 (.s 10 24) (.s 10 50) (.n 98 (.n 70 (.s
  26 70) (.n 6 (.s 6 24) (.s 6 48) (.n 1 (.n 25 (.s 1 24) (.s 25 25) (.n 49 (.s 49 49) (.n 97 (.s
  1 96) (.s 48 49) (.g 12 25 6)) (.g 4 25 2))) (.n 49 (.s 49 49) (.s 1 48) (.n 25 (.n 71 (.s 25
  71) (.s 1 70) (.g 2 49 2)) (.s 25 25) (.g 4 25 2))) (.g 1 1 1))) (.g 10 20 4)) (.s 48 50) (.g 8
  10 8))) (.g 2 12 4)) (.g 2 8 4))) (.s 48 48) (.g 8 8 8)) (.s 30 30) (.g 2 8 2))) (.g 20 20 2))
  (.g 12 20 2)) (.n 52 (.n 8 (.n 42 (.s 8 34) (.n 44 (.s 8 44) (.n 16 (.s 8 8) (.s 16 26) (.n 68
  (.s 34 34) (.s 26 42) (.n 4 (.s 4 4) (.s 4 44) (.g 12 16 4)))) (.g 12 12 2)) (.g 2 20 2)) (.n 18
  (.s 18 34) (.s 8 18) (.n 40 (.n 56 (.n 58 (.s 24 34) (.n 50 (.n 16 (.s 16 24) (.s 8 8) (.n 74
  (.s 24 50) (.s 26 48) (.n 4 (.s 4 52) (.s 4 4) (.g 16 18 4)))) (.s 8 50) (.g 12 18 2)) (.g 18 20
  2)) (.s 8 48) (.g 18 18 2)) (.s 8 40) (.g 2 18 2))) (.n 96 (.n 104 (.s 52 52) (.n 44 (.s 44 52)
  (.n 60 (.n 36 (.s 24 36) (.n 84 (.s 24 60) (.s 36 48) (.g 2 2 8)) (.g 8 8 2)) (.s 44 60) (.g 20
  20 2)) (.g 12 12 2)) (.g 12 12 8)) (.s 48 48) (.g 8 8 8))) (.s 26 26) (.g 12 20 2)) (.n 58 (.s
  24 34) (.n 10 (.s 10 24) (.s 10 48) (.n 8 (.n 4 (.s 4 4) (.n 44 (.n 52 (.s 8 44) (.s 4 48) (.g
  12 20 2)) (.s 4 44) (.g 12 12 2)) (.g 2 4 2)) (.n 4 (.n 40 (.n 56 (.n 44 (.s 4 40) (.n 52 (.s 4
  52) (.s 8 44) (.g 12 20 2)) (.g 12 12 2)) (.s 8 48) (.g 10 26 2)) (.s 8 40) (.g 10 10 2)) (.s 4
  4) (.g 2 4 2)) (.n 96 (.n 72 (.s 24 72) (.n 36 (.n 60 (.s 24 36) (.n 30 (.n 4 (.s 4 30) (.n 54
  (.s 24 30) (.s 4 54) (.g 8 26 2)) (.g 2 4 2)) (.s 30 30) (.g 2 8 2)) (.g 20 20 2)) (.s 36 36)
  (.g 8 8 2)) (.g 26 26 2)) (.s 48 48) (.g 8 8 8)))) (.g 12 26 2))

def tree12_104_75 : Tree :=
  .n 40 (.n 36 (.s 4 36) (.n 44 (.s 4 40) (.n 8 (.s 4 4) (.s 8 36) (.n 84 (.n 96 (.n 100 (.s 4 96)
  (.n 80 (.s 4 80) (.s 36 44) (.n 52 (.n 88 (.s 4 84) (.s 44 44) (.n 56 (.s 4 52) (.s 44 56) (.g
  12 56 2))) (.s 48 52) (.g 8 52 2))) (.g 12 68 2)) (.s 48 48) (.g 8 68 2)) (.s 36 48) (.g 2 2
  8))) (.g 12 12 2)) (.g 12 36 2)) (.n 6 (.n 8 (.s 4 4) (.s 8 40) (.n 96 (.n 30 (.s 6 24) (.n 90
  (.s 6 90) (.n 20 (.s 4 20) (.s 20 20) (.n 42 (.n 60 (.n 36 (.s 6 36) (.n 84 (.s 24 60) (.s 36
  48) (.g 2 2 8)) (.g 8 8 2)) (.s 30 30) (.g 20 20 2)) (.s 42 48) (.g 2 20 2))) (.g 2 68 2)) (.g 2
  8 2)) (.s 48 48) (.g 8 68 2))) (.s 6 34) (.g 2 6 6)) (.n 8 (.s 4 4) (.n 3 (.n 1 (.s 1 3) (.n 6
  (.s 3 3) (.n 28 (.s 4 24) (.s 6 28) (.n 20 (.s 4 20) (.n 10 (.n 5 (.s 5 5) (.s 1 5) (.n 9 (.n 54
  (.n 15 (.s 9 15) (.n 30 (.s 24 30) (.s 15 15) (.g 5 5 2)) (.g 5 15 2)) (.s 6 48) (.g 2 2 5)) (.s
  1 8) (.g 9 9 5))) (.s 10 10) (.g 10 10 2)) (.g 20 28 2))) (.g 2 6 6)) (.g 1 1 1)) (.n 6 (.n 10
  (.s 4 6) (.n 18 (.s 6 18) (.s 8 10) (.g 2 18 2)) (.g 10 10 2)) (.s 3 3) (.g 2 6 6)) (.n 17 (.n 7
  (.s 7 17) (.n 1 (.n 18 (.s 1 17) (.n 25 (.s 1 24) (.s 7 18) (.g 2 3 2)) (.g 2 18 2)) (.s 1 7)
  (.g 1 1 1)) (.g 3 7 3)) (.s 17 17) (.g 3 17 2))) (.g 8 12 2))

def tree12_104_76 : Tree :=
  .n 68 (.n 44 (.s 24 44) (.n 92 (.s 24 68) (.s 44 48) (.n 8 (.n 60 (.s 8 60) (.n 4 (.s 4 4) (.s 4
  44) (.n 26 (.n 50 (.s 24 26) (.n 16 (.s 8 8) (.s 16 34) (.n 6 (.n 94 (.s 26 68) (.s 34 60) (.n
  62 (.s 6 62) (.n 28 (.n 30 (.s 6 24) (.s 30 30) (.n 22 (.s 6 22) (.s 22 22) (.g 22 30 4))) (.s
  28 34) (.g 4 4 2)) (.g 12 62 2))) (.s 6 44) (.g 16 16 6))) (.g 2 50 4)) (.s 26 34) (.g 2 4 2)))
  (.g 12 60 2)) (.n 36 (.n 60 (.s 24 36) (.n 104 (.s 36 68) (.s 44 60) (.n 10 (.n 82 (.n 72 (.s 10
  72) (.n 26 (.s 10 26) (.s 8 26) (.n 4 (.n 6 (.s 4 6) (.n 3 (.n 1 (.s 1 3) (.n 9 (.n 78 (.s 4 78)
  (.s 6 72) (.n 5 (.s 4 5) (.s 1 5) (.g 2 26 5))) (.s 1 8) (.g 2 12 9)) (.g 1 1 1)) (.s 3 3) (.g 3
  3 2)) (.g 6 26 6)) (.s 4 4) (.g 2 4 2))) (.g 12 72 2)) (.s 34 48) (.g 2 82 2)) (.s 10 34) (.g 2
  2 10))) (.g 12 60 2)) (.s 8 36) (.g 36 36 2)) (.n 4 (.n 10 (.n 64 (.s 4 64) (.n 6 (.s 4 6) (.n
  30 (.n 40 (.s 10 30) (.s 6 34) (.g 8 12 2)) (.s 30 34) (.g 2 8 2)) (.g 6 6 8)) (.g 8 64 2)) (.s
  10 34) (.g 2 10 8)) (.s 4 44) (.g 4 8 8)))) (.g 12 12 2)) (.s 34 34) (.n 4 tree12_104_75 (.n 44
  (.n 8 (.n 52 (.s 8 44) (.s 4 48) (.n 16 (.s 8 8) (.n 20 (.s 20 24) (.s 4 16) (.g 12 20 2)) (.g
  16 16 2))) (.s 4 4) (.n 30 (.n 6 (.s 6 24) (.n 40 (.n 84 (.s 40 44) (.n 36 (.n 90 (.n 46 (.s 44
  46) (.n 94 (.n 14 (.s 14 30) (.s 14 34) (.n 42 (.n 52 (.s 42 52) (.s 4 48) (.n 80 (.s 36 44) (.s
  4 80) (.g 8 52 2))) (.s 4 42) (.g 8 14 2))) (.s 46 48) (.g 2 12 8)) (.g 2 46 2)) (.s 6 84) (.g 2
  68 2)) (.s 36 48) (.g 8 8 2)) (.g 2 2 8)) (.s 6 34) (.g 8 12 2)) (.g 2 6 6)) (.s 4 30) (.g 2 8
  2))) (.s 4 44) (.g 12 12 2)) (.n 14 (.n 28 (.s 14 14) (.n 6 (.n 56 (.n 20 (.s 6 14) (.s 20 28)
  (.n 62 (.s 6 56) (.s 28 34) (.g 2 20 4))) (.s 28 28) (.g 4 12 4)) (.s 6 28) (.g 2 6 6)) (.g 4 4
  2)) (.s 14 34) (.g 14 14 4)))

def tree12_104_77 : Tree :=
  .n 26 (.n 28 (.n 4 (.s 4 24) (.n 14 (.s 14 14) (.n 10 (.n 16 (.s 10 16) (.s 4 12) (.n 38 (.s 10
  28) (.n 52 (.s 24 28) (.s 14 38) (.g 16 16 2)) (.g 2 16 2))) (.s 4 10) (.n 18 (.n 6 (.s 6 18)
  (.s 6 6) (.n 36 (.s 18 18) (.n 22 (.n 40 (.s 18 22) (.s 4 36) (.g 10 10 2)) (.s 14 22) (.g 6 22
  2)) (.g 6 10 2))) (.s 4 14) (.g 10 18 2))) (.g 14 14 2)) (.g 4 4 4)) (.n 14 (.n 40 (.s 14 26)
  (.s 12 28) (.n 10 (.s 10 14) (.n 18 (.n 4 (.s 4 14) (.n 6 (.s 6 18) (.s 4 6) (.n 32 (.s 14 18)
  (.s 4 28) (.g 6 6 2))) (.g 4 4 4)) (.s 10 18) (.g 2 18 2)) (.g 10 10 2))) (.s 14 14) (.g 14 14
  2)) (.n 6 (.n 50 (.s 24 26) (.n 8 (.n 4 (.s 4 4) (.n 14 (.s 6 8) (.n 16 (.s 8 8) (.s 4 12) (.n
  38 (.n 64 (.s 26 38) (.s 14 50) (.g 16 28 2)) (.s 12 38) (.g 2 16 2))) (.g 14 14 2)) (.g 4 4 2))
  (.n 4 (.n 20 (.s 4 20) (.s 8 12) (.n 42 (.n 16 (.s 16 26) (.s 8 8) (.n 38 (.s 4 38) (.s 12 38)
  (.g 2 16 2))) (.s 8 42) (.g 2 20 2))) (.s 4 4) (.g 4 4 2)) (.n 20 (.s 6 20) (.n 30 (.s 6 24) (.s
  20 30) (.g 2 8 2)) (.g 8 20 2))) (.g 2 28 2)) (.s 6 6) (.g 2 6 2))) (.n 14 (.n 38 (.s 14 24) (.s
  12 26) (.n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4 12) (.g 2 16 2)) (.g 4 4 4)) (.n 4 (.n 16 (.n
  18 (.s 4 14) (.s 8 18) (.n 10 (.s 4 10) (.n 40 (.s 16 24) (.n 28 (.s 4 24) (.s 12 28) (.n 50 (.n
  66 (.s 16 50) (.s 26 40) (.g 18 28 2)) (.s 10 40) (.g 2 28 2))) (.g 2 18 2)) (.g 10 18 2))) (.s
  8 8) (.g 2 16 2)) (.s 4 4) (.g 4 4 4)) (.n 10 (.s 10 14) (.n 16 (.n 20 (.n 36 (.s 16 20) (.s 10
  26) (.g 8 8 2)) (.s 10 10) (.g 8 20 2)) (.s 10 16) (.g 2 16 2)) (.g 8 10 2)))) (.s 12 14) (.g 14
  14 2)) (.g 2 26 2)

def tree12_104_78 : Tree :=
  .n 28 (.n 4 (.s 4 24) (.n 14 (.s 14 14) (.n 8 (.n 10 (.n 18 (.s 8 10) (.s 4 14) (.g 2 18 2)) (.s
  4 10) (.g 10 10 2)) (.s 4 4) (.g 8 12 2)) (.g 14 14 2)) (.g 4 4 4)) (.n 14 (.n 10 (.s 10 14) (.n
  18 (.n 4 (.s 4 14) (.n 8 (.n 16 (.s 8 8) (.n 26 (.s 8 18) (.s 10 16) (.g 2 26 2)) (.g 12 16 2))
  (.s 4 4) (.g 8 12 2)) (.g 4 4 4)) (.s 10 18) (.g 2 18 2)) (.g 10 10 2)) (.s 14 14) (.g 14 14 2))
  (.n 20 (.n 4 (.s 4 20) (.n 10 (.s 10 10) (.n 8 (.n 6 (.n 14 (.s 6 8) (.s 4 10) (.g 14 14 2)) (.s
  4 6) (.g 2 6 2)) (.s 4 4) (.g 8 12 2)) (.g 10 10 2)) (.g 4 4 2)) (.n 10 (.n 14 (.s 10 14) (.n 34
  (.s 10 24) (.s 14 20) (.g 2 12 2)) (.g 14 14 2)) (.s 10 10) (.g 10 10 2)) (.n 34 (.n 10 (.s 10
  24) (.n 68 (.s 34 34) (.n 3 (.n 6 (.s 3 3) (.n 4 (.n 16 (.n 8 (.s 4 4) (.n 18 (.s 16 18) (.s 8
  10) (.g 2 18 2)) (.g 8 12 2)) (.s 6 10) (.g 12 16 2)) (.s 4 6) (.g 4 4 2)) (.g 2 6 2)) (.n 6 (.n
  18 (.s 6 18) (.n 8 (.n 4 (.s 4 4) (.n 14 (.s 6 8) (.s 4 10) (.g 14 14 2)) (.g 4 4 2)) (.s 8 10)
  (.g 8 12 2)) (.g 2 18 2)) (.s 3 3) (.g 2 6 2)) (.n 78 (.n 44 (.s 34 44) (.n 54 (.s 24 54) (.s 10
  44) (.g 12 12 3)) (.g 12 12 2)) (.s 10 68) (.g 20 28 3))) (.g 20 28 2)) (.g 10 10 2)) (.n 68 (.n
  44 (.s 24 44) (.n 10 (.n 14 (.s 10 14) (.n 78 (.s 10 68) (.s 34 44) (.n 30 (.n 6 (.s 6 24) (.n
  38 (.s 30 38) (.s 6 38) (.g 20 38 2)) (.g 2 6 2)) (.s 14 30) (.g 28 30 2))) (.g 14 14 2)) (.s 10
  34) (.g 10 10 2)) (.g 12 12 2)) (.s 34 34) (.g 20 28 2)) (.g 2 12 2)))

def tree12_104_79 : Tree :=
  .n 48 (.s 24 24) (.n 12 (.s 12 12) tree12_104_73 (.n 34 (.n 20 (.n 44 (.s 20 24) (.n 4 (.s 4 20)
  (.s 4 44) (.n 54 (.s 20 34) (.n 10 (.s 10 10) (.s 10 44) (.n 40 (.s 20 20) (.n 14 (.s 14 20) (.s
  14 40) (.n 68 (.s 34 34) (.n 28 (.n 52 (.s 24 28) (.n 56 (.s 28 28) (.n 26 (.n 104 (.n 46 (.s 20
  26) (.n 6 (.s 6 20) (.s 6 40) (.n 80 (.s 24 80) (.s 40 40) (.g 6 14 6))) (.g 12 14 2)) (.s 48
  56) (.g 2 2 10)) (.s 26 26) (.g 2 4 2)) (.g 2 14 4)) (.g 2 10 4)) (.s 28 40) (.g 4 4 2)) (.g 14
  14 4))) (.g 10 10 2))) (.g 2 12 4))) (.g 12 12 2)) (.n 10 (.s 10 24) (.s 10 10) (.n 40 (.n 68
  (.s 34 34) (.s 20 48) (.n 6 (.s 6 34) (.n 42 (.n 4 (.n 38 (.s 4 34) (.n 44 (.s 4 40) (.s 6 38)
  (.g 12 12 2)) (.g 10 38 2)) (.n 44 (.n 8 (.s 8 34) (.s 4 4) (.n 84 (.s 40 44) (.n 90 (.n 46 (.s
  44 46) (.n 38 (.n 16 (.s 16 24) (.s 4 16) (.n 52 (.s 38 52) (.s 4 48) (.g 16 16 2))) (.s 38 46)
  (.g 8 10 2)) (.g 2 46 2)) (.s 6 84) (.g 2 68 2)) (.g 2 2 8))) (.s 4 44) (.g 12 12 2)) (.n 14 (.n
  26 (.s 14 26) (.s 6 20) (.g 2 4 2)) (.s 6 14) (.g 14 14 4))) (.s 6 42) (.g 10 12 2)) (.g 2 6
  6))) (.s 20 20) (.g 10 10 2))) tree12_104_74) tree12_104_76 (.g 2 12 2))) (.n 12 (.s 12 12)
  tree12_104_77 (.n 40 (.n 16 (.s 16 24) (.n 80 (.s 40 40) (.n 64 (.s 24 40) (.s 16 64) (.n 32 (.n
  8 (.s 8 24) (.s 8 8) (.n 20 (.s 20 20) (.n 4 (.n 36 (.s 4 32) (.s 16 20) (.g 8 8 2)) (.s 4 16)
  (.g 4 4 4)) (.g 8 20 2))) (.s 16 16) (.g 12 32 2))) (.g 12 48 2)) (.g 12 16 2)) (.n 80 (.n 4 (.n
  20 (.s 4 20) (.s 20 20) (.n 8 (.s 4 4) (.n 16 (.n 32 (.s 16 16) (.s 8 32) (.n 64 (.s 16 64) (.n
  84 (.s 4 80) (.n 42 (.n 44 (.n 26 (.s 16 26) (.n 60 (.s 16 44) (.n 14 (.n 10 (.s 4 10) (.n 54
  (.n 70 (.s 16 54) (.s 10 60) (.g 2 48 2)) (.s 10 54) (.g 2 32 2)) (.g 2 10 2)) (.s 14 26) (.g 14
  14 2)) (.g 20 20 2)) (.g 2 26 2)) (.s 40 44) (.g 12 12 2)) (.s 42 42) (.g 2 20 2)) (.g 32 32 2))
  (.g 12 32 2))) (.s 8 8) (.g 12 16 2)) (.g 8 20 2))) (.n 44 (.n 20 (.s 20 24) (.s 20 20) (.n 8
  (.n 16 (.s 8 8) (.n 52 (.s 8 44) (.n 36 (.s 8 36) (.s 4 36) (.n 68 (.s 24 44) (.s 16 52) (.g 12
  36 2))) (.g 12 20 2)) (.g 12 16 2)) (.s 4 4) (.g 8 20 2))) (.s 4 40) (.g 12 12 2)) (.g 4 4 4))
  (.s 40 40) (.g 12 48 2)) tree12_104_78))

def tree12_104_80 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 20 (.s 10 10) (.n 38 (.s 10 38) (.n 58 (.s 10 48) (.s 20 38) (.n 19 (.n
  29 (.s 10 19) (.s 5 24) (.n 9 (.s 9 10) (.n 11 (.n 8 (.s 8 11) (.s 8 20) (.n 1 (.s 1 10) (.n 21
  (.s 10 11) (.s 1 20) (.n 43 (.n 62 (.s 19 43) (.s 24 38) (.g 21 21 2)) (.s 5 38) (.g 2 21 2)))
  (.g 1 8 2))) (.s 9 11) (.g 11 29 2)) (.g 9 29 2))) (.s 5 19) (.g 19 19 2))) (.g 2 38 2)) (.g 20
  20 2)) (.g 5 5 5)) (.n 5 (.n 20 (.n 38 (.n 8 (.s 8 12) (.s 8 28) (.n 32 (.s 12 20) (.n 96 (.s 48
  48) (.n 18 (.s 18 20) (.s 10 18) (.n 4 (.n 22 (.n 46 (.n 40 (.s 20 20) (.n 84 (.s 38 46) (.n 26
  (.s 4 22) (.s 10 26) (.n 64 (.n 1 (.s 1 4) (.n 68 (.s 4 64) (.s 28 40) (.n 6 (.s 6 6) (.n 3 (.n
  90 (.n 86 (.s 4 86) (.s 10 86) (.n 7 (.s 3 4) (.s 1 6) (.g 8 8 7))) (.s 6 84) (.g 2 68 2)) (.s 3
  3) (.g 3 3 2)) (.g 2 6 6))) (.g 8 8 1)) (.s 24 40) (.g 18 26 2))) (.g 2 2 8)) (.g 2 18 2)) (.s
  10 36) (.g 8 18 2)) (.s 10 22) (.g 18 22 2)) (.s 4 24) (.g 2 18 4))) (.g 8 8 8)) (.g 8 32 2)))
  (.s 10 28) (.g 2 38 2)) (.s 10 10) (.g 20 20 2)) (.s 5 5) (.g 5 5 5)) (.n 4 (.n 52 (.s 4 48) (.s
  24 28) (.n 16 (.s 4 12) (.n 20 (.n 32 (.s 12 20) (.s 16 16) (.g 2 10 2)) (.s 16 20) (.g 20 20
  2)) (.g 16 16 2))) (.s 4 24) (.g 10 10 4))

def tree12_104_81 : Tree :=
  .n 36 (.s 12 36) (.n 60 (.s 12 48) (.s 24 36) (.n 28 (.n 20 (.s 20 28) (.n 16 (.s 12 16) (.s 16
  20) (.n 96 (.s 48 48) (.n 40 (.s 12 28) (.s 20 20) (.n 76 (.s 28 48) (.s 20 76) (.g 16 40 2)))
  (.g 16 60 2))) (.g 20 20 2)) tree12_104_80 (.n 6 (.s 6 6) (.n 3 (.n 8 (.n 4 (.s 4 4) (.n 20 (.s
  8 12) (.s 4 20) (.g 20 20 2)) (.g 4 4 2)) (.n 4 (.n 16 (.s 4 12) (.s 8 8) (.n 1 (.s 1 3) (.n 52
  (.s 4 48) (.n 76 (.n 38 (.s 38 38) (.n 44 (.s 4 44) (.s 6 38) (.n 80 (.s 4 76) (.n 7 (.s 3 4)
  (.s 1 6) (.n 79 (.s 3 76) (.s 1 79) (.g 2 7 7))) (.g 16 44 2))) (.g 2 16 2)) (.s 24 52) (.g 28
  28 2)) (.g 16 16 2)) (.g 2 16 1))) (.s 4 4) (.g 4 4 2)) (.n 30 (.n 96 (.s 48 48) (.n 90 (.n 42
  (.s 12 30) (.s 6 36) (.n 102 (.s 12 90) (.s 6 96) (.n 1 (.n 4 (.s 1 3) (.n 20 (.n 32 (.s 12 20)
  (.s 4 32) (.g 8 32 2)) (.s 4 20) (.g 2 20 2)) (.g 4 4 2)) (.n 5 (.n 7 (.s 5 7) (.s 1 6) (.n 25
  (.s 5 25) (.s 1 24) (.g 7 25 7))) (.s 1 5) (.g 2 8 5)) (.g 8 42 1)))) (.s 6 90) (.g 2 8 8)) (.g
  8 8 8)) (.s 6 24) (.g 2 8 2))) (.s 3 3) (.g 2 28 3)) (.g 2 6 2)))) (.n 4 (.n 8 (.s 4 4) (.n 16
  (.s 4 12) (.s 8 8) (.n 52 (.s 4 48) (.n 60 (.s 12 48) (.s 8 52) (.n 96 (.s 48 48) (.n 72 (.n 76
  (.s 4 72) (.s 24 52) (.n 28 (.n 20 (.s 20 28) (.n 40 (.s 12 28) (.s 20 20) (.g 16 40 2)) (.g 20
  20 2)) (.s 24 28) (.g 28 28 2))) (.s 24 72) (.g 16 36 2)) (.g 16 60 2))) (.g 16 16 2))) (.g 8 8
  2)) (.n 8 (.n 20 (.s 8 12) (.s 4 20) (.n 60 (.s 12 48) (.n 56 (.s 8 48) (.s 4 56) (.n 16 (.s 8
  8) (.n 96 (.s 48 48) (.n 92 (.n 40 (.s 8 40) (.s 16 24) (.n 80 (.s 12 80) (.s 16 80) (.g 20 40
  2))) (.s 4 92) (.g 36 36 2)) (.g 20 56 2)) (.g 16 20 2))) (.g 20 20 2))) (.s 4 4) (.g 8 8 2))
  (.n 60 (.s 12 48) (.n 14 (.n 26 (.s 12 14) (.n 28 (.s 14 14) (.n 34 (.s 14 34) (.s 26 34) (.n 56
  (.n 88 (.n 8 (.s 8 48) (.n 76 (.s 12 76) (.n 32 (.s 32 56) (.s 8 24) (.n 104 (.s 48 56) (.s 28
  76) (.g 32 32 4))) (.g 2 34 4)) (.g 8 8 2)) (.s 28 60) (.g 34 34 2)) (.s 28 28) (.g 2 34 2)))
  (.g 4 4 2)) (.g 2 4 2)) (.n 28 (.n 46 (.n 92 (.s 46 46) (.n 78 (.n 74 (.s 28 46) (.s 14 60) (.n
  30 (.s 30 48) (.s 30 30) (.g 4 30 4))) (.s 14 78) (.g 2 36 4)) (.g 36 36 2)) (.s 14 46) (.g 2 4
  4)) (.s 14 14) (.g 4 4 2)) (.g 2 14 2)) (.g 4 36 2)))

def tree12_104_82 : Tree :=
  .n 8 (.n 36 (.s 8 36) (.n 60 (.n 104 (.s 44 60) (.s 36 68) (.n 72 (.n 10 (.s 10 34) (.n 42 (.s 8
  34) (.n 82 (.s 34 48) (.n 26 (.s 8 26) (.s 10 26) (.n 6 (.n 4 (.s 4 4) (.n 3 (.s 3 3) (.n 1 (.n
  9 (.s 1 8) (.n 78 (.s 6 72) (.s 4 78) (.n 5 (.s 1 5) (.s 4 5) (.g 2 26 5))) (.g 2 12 9)) (.s 1
  3) (.g 1 1 1)) (.g 3 3 2)) (.g 2 4 2)) (.s 6 36) (.g 6 26 6))) (.g 2 82 2)) (.g 42 42 2)) (.g 2
  2 10)) (.s 36 36) (.g 12 72 2))) (.s 24 36) (.g 12 60 2)) (.g 36 36 2)) (.n 60 (.n 4 (.s 4 44)
  (.s 4 4) (.n 26 (.s 26 34) (.n 50 (.n 16 (.s 16 34) (.s 8 8) (.n 6 (.s 6 44) (.n 94 (.s 34 60)
  (.s 26 68) (.n 62 (.n 28 (.s 28 34) (.n 36 (.n 40 (.n 54 (.n 27 (.s 27 27) (.n 1 (.n 37 (.s 1
  36) (.n 9 (.n 18 (.s 9 9) (.s 6 18) (.n 74 (.s 34 40) (.s 6 68) (.g 16 18 4))) (.s 9 28) (.g 2 2
  9)) (.g 37 37 2)) (.s 1 26) (.g 1 1 1)) (.g 27 27 4)) (.s 26 28) (.g 2 12 4)) (.s 28 40) (.g 4
  16 2)) (.s 8 28) (.g 4 12 2)) (.g 4 4 2)) (.s 6 62) (.g 12 62 2))) (.g 16 16 6))) (.s 24 26) (.g
  2 50 4)) (.g 2 4 2))) (.s 8 60) (.g 12 60 2)) (.n 4 (.s 4 44) (.n 10 (.s 10 34) (.n 64 (.n 6 (.n
  30 (.s 30 34) (.n 40 (.s 6 34) (.s 10 30) (.g 8 12 2)) (.g 2 8 2)) (.s 4 6) (.g 6 6 8)) (.s 4
  64) (.g 8 64 2)) (.g 2 10 8)) (.g 4 8 8))

def tree12_104_83 : Tree :=
  .n 40 (.n 6 (.s 6 34) (.n 8 (.s 8 40) (.s 4 4) (.n 30 (.n 96 (.s 48 48) (.n 90 (.n 20 (.s 20 20)
  (.s 4 20) (.n 42 (.s 42 48) (.n 60 (.s 30 30) (.n 36 (.n 84 (.s 36 48) (.s 24 60) (.g 2 2 8))
  (.s 6 36) (.g 8 8 2)) (.g 20 20 2)) (.g 2 20 2))) (.s 6 90) (.g 2 68 2)) (.g 8 68 2)) (.s 6 24)
  (.g 2 8 2))) (.g 2 6 6)) (.n 36 (.n 44 (.n 8 (.s 8 36) (.s 4 4) (.n 84 (.s 36 48) (.n 96 (.s 48
  48) (.n 100 (.n 80 (.s 36 44) (.s 4 80) (.n 52 (.s 48 52) (.n 88 (.s 44 44) (.s 4 84) (.n 56 (.s
  44 56) (.s 4 52) (.g 12 56 2))) (.g 8 52 2))) (.s 4 96) (.g 12 68 2)) (.g 8 68 2)) (.g 2 2 8)))
  (.s 4 40) (.g 12 12 2)) (.s 4 36) (.g 12 36 2)) (.n 8 (.n 3 (.n 6 (.s 3 3) (.n 10 (.n 18 (.s 8
  10) (.s 6 18) (.g 2 18 2)) (.s 4 6) (.g 10 10 2)) (.g 2 6 6)) (.n 1 (.n 6 (.n 28 (.s 6 28) (.s 4
  24) (.n 20 (.n 10 (.s 10 10) (.n 5 (.s 1 5) (.s 5 5) (.n 9 (.s 1 8) (.n 54 (.s 6 48) (.n 15 (.n
  30 (.s 15 15) (.s 24 30) (.g 5 5 2)) (.s 9 15) (.g 5 15 2)) (.g 2 2 5)) (.g 9 9 5))) (.g 10 10
  2)) (.s 4 20) (.g 20 28 2))) (.s 3 3) (.g 2 6 6)) (.s 1 3) (.g 1 1 1)) (.n 17 (.s 17 17) (.n 7
  (.n 1 (.s 1 7) (.n 18 (.n 25 (.s 7 18) (.s 1 24) (.g 2 3 2)) (.s 1 17) (.g 2 18 2)) (.g 1 1 1))
  (.s 7 17) (.g 3 7 3)) (.g 3 17 2))) (.s 4 4) (.g 8 12 2))

def tree12_104_84 : Tree :=
  .n 26 (.n 52 (.s 26 26) (.n 8 (.n 18 (.s 8 18) (.s 18 34) (.n 58 (.n 56 (.s 8 48) (.n 10 (.s 10
  48) (.s 10 24) (.n 32 (.s 26 32) (.s 24 32) (.g 2 10 2))) (.g 18 18 2)) (.s 24 34) (.g 18 20
  2))) (.n 42 (.n 44 (.n 16 (.s 16 26) (.s 8 8) (.n 68 (.s 26 42) (.s 34 34) (.n 4 (.s 4 44) (.s 4
  4) (.g 12 16 4)))) (.s 8 44) (.g 12 12 2)) (.s 8 34) (.g 2 20 2)) (.n 104 (.n 96 (.s 48 48) (.n
  44 (.n 60 (.s 44 60) (.n 36 (.n 84 (.s 36 48) (.s 24 60) (.g 2 2 8)) (.s 24 36) (.g 8 8 2)) (.g
  20 20 2)) (.s 44 52) (.g 12 12 2)) (.g 8 8 8)) (.s 52 52) (.g 12 12 8))) (.g 12 20 2)) (.n 52
  (.n 60 (.n 8 (.s 8 52) (.s 8 26) (.n 30 (.s 30 30) (.n 96 (.s 48 48) (.n 4 (.s 4 48) (.s 4 26)
  (.n 50 (.n 54 (.n 10 (.s 10 50) (.s 10 24) (.n 70 (.n 98 (.s 48 50) (.n 6 (.s 6 48) (.s 6 24)
  (.n 1 (.n 49 (.s 1 48) (.s 49 49) (.n 25 (.s 25 25) (.n 71 (.s 1 70) (.s 25 71) (.g 2 49 2)) (.g
  4 25 2))) (.n 25 (.s 25 25) (.s 1 24) (.n 49 (.n 97 (.s 48 49) (.s 1 96) (.g 12 25 6)) (.s 49
  49) (.g 4 25 2))) (.g 1 1 1))) (.g 8 10 8)) (.s 26 70) (.g 10 20 4))) (.s 24 30) (.g 2 12 4))
  (.s 24 26) (.g 2 8 4))) (.g 8 8 8)) (.g 2 8 2))) (.s 26 34) (.g 20 20 2)) (.s 26 26) (.g 12 20
  2)) (.n 58 (.n 10 (.s 10 48) (.s 10 24) (.n 8 (.n 4 (.s 4 4) (.n 40 (.s 8 40) (.n 56 (.s 8 48)
  (.n 44 (.n 52 (.s 8 44) (.s 4 52) (.g 12 20 2)) (.s 4 40) (.g 12 12 2)) (.g 10 26 2)) (.g 10 10
  2)) (.g 2 4 2)) (.n 4 (.n 44 (.s 4 44) (.n 52 (.s 4 48) (.s 8 44) (.g 12 20 2)) (.g 12 12 2))
  (.s 4 4) (.g 2 4 2)) (.n 96 (.s 48 48) (.n 72 (.n 36 (.s 36 36) (.n 60 (.n 30 (.s 30 30) (.n 4
  (.n 54 (.s 4 54) (.s 24 30) (.g 8 26 2)) (.s 4 30) (.g 2 4 2)) (.g 2 8 2)) (.s 24 36) (.g 20 20
  2)) (.g 8 8 2)) (.s 24 72) (.g 26 26 2)) (.g 8 8 8)))) (.s 24 34) (.g 12 26 2))

def tree12_104_85 : Tree :=
  .n 34 (.n 68 (.s 34 34) (.n 44 (.n 92 (.s 44 48) (.s 24 68) tree12_104_82) (.s 24 44) (.g 12 12
  2)) (.n 4 (.n 44 (.s 4 44) (.n 8 (.s 4 4) (.n 52 (.s 4 48) (.s 8 44) (.n 16 (.n 20 (.s 4 16) (.s
  20 24) (.g 12 20 2)) (.s 8 8) (.g 16 16 2))) (.n 30 (.s 4 30) (.n 6 (.n 40 (.s 6 34) (.n 84 (.n
  36 (.s 36 48) (.n 90 (.s 6 84) (.n 46 (.n 94 (.s 46 48) (.n 14 (.s 14 34) (.s 14 30) (.n 42 (.s
  4 42) (.n 52 (.s 4 48) (.s 42 52) (.n 80 (.s 4 80) (.s 36 44) (.g 8 52 2))) (.g 8 14 2))) (.g 2
  12 8)) (.s 44 46) (.g 2 46 2)) (.g 2 68 2)) (.g 8 8 2)) (.s 40 44) (.g 2 2 8)) (.g 8 12 2)) (.s
  6 24) (.g 2 6 6)) (.g 2 8 2))) (.g 12 12 2)) tree12_104_83 (.n 14 (.s 14 34) (.n 28 (.n 6 (.s 6
  28) (.n 56 (.s 28 28) (.n 20 (.s 20 28) (.s 6 14) (.n 62 (.s 28 34) (.s 6 56) (.g 2 20 4))) (.g
  4 12 4)) (.g 2 6 6)) (.s 14 14) (.g 4 4 2)) (.g 14 14 4)))) (.n 20 (.n 10 (.s 10 10) (.s 10 24)
  (.n 40 (.s 20 20) (.n 68 (.s 20 48) (.s 34 34) (.n 6 (.n 42 (.s 6 42) (.n 4 (.n 44 (.s 4 44) (.n
  8 (.s 4 4) (.s 8 34) (.n 84 (.n 90 (.s 6 84) (.n 46 (.n 38 (.s 38 46) (.n 16 (.s 4 16) (.s 16
  24) (.n 52 (.s 4 48) (.s 38 52) (.g 16 16 2))) (.g 8 10 2)) (.s 44 46) (.g 2 46 2)) (.g 2 68 2))
  (.s 40 44) (.g 2 2 8))) (.g 12 12 2)) (.n 38 (.n 44 (.s 6 38) (.s 4 40) (.g 12 12 2)) (.s 4 34)
  (.g 10 38 2)) (.n 16 (.n 64 (.s 16 48) (.s 24 40) (.g 12 12 4)) (.s 16 24) (.g 12 16 4))) (.g 10
  12 2)) (.s 6 34) (.g 2 6 6))) (.g 10 10 2))) (.n 44 (.n 4 (.s 4 44) (.s 4 20) (.n 54 (.n 10 (.s
  10 44) (.s 10 10) (.n 40 (.n 14 (.s 14 40) (.s 14 20) (.n 68 (.n 28 (.s 28 40) (.n 52 (.n 56 (.n
  26 (.s 26 26) (.n 104 (.s 48 56) (.n 46 (.n 6 (.s 6 40) (.s 6 20) (.n 80 (.s 40 40) (.s 24 80)
  (.g 6 14 6))) (.s 20 26) (.g 12 14 2)) (.g 2 2 10)) (.g 2 4 2)) (.s 28 28) (.g 2 14 4)) (.s 24
  28) (.g 2 10 4)) (.g 4 4 2)) (.s 34 34) (.g 14 14 4))) (.s 20 20) (.g 10 10 2))) (.s 20 34) (.g
  2 12 4))) (.s 20 24) (.g 12 12 2)) tree12_104_84) (.g 2 12 2)

def tree12_104_86 : Tree :=
  .n 26 (.n 14 (.s 12 14) (.n 38 (.s 12 26) (.s 14 24) (.n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.n 18
  (.s 8 18) (.s 4 14) (.n 10 (.n 40 (.n 28 (.s 12 28) (.s 4 24) (.n 50 (.s 10 40) (.n 66 (.s 26
  40) (.s 16 50) (.g 18 28 2)) (.g 2 28 2))) (.s 16 24) (.g 2 18 2)) (.s 4 10) (.g 10 18 2))) (.g
  2 16 2)) (.g 4 4 4)) (.n 4 (.n 16 (.s 4 12) (.s 8 8) (.g 2 16 2)) (.s 4 4) (.g 4 4 4)) (.n 10
  (.n 16 (.s 10 16) (.n 20 (.s 10 10) (.n 36 (.s 10 26) (.s 16 20) (.g 8 8 2)) (.g 8 20 2)) (.g 2
  16 2)) (.s 10 14) (.g 8 10 2)))) (.g 14 14 2)) (.n 28 (.n 14 (.s 14 14) (.n 40 (.s 12 28) (.s 14
  26) (.n 10 (.n 18 (.s 10 18) (.n 4 (.n 6 (.s 4 6) (.s 6 18) (.n 32 (.s 4 28) (.s 14 18) (.g 6 6
  2))) (.s 4 14) (.g 4 4 4)) (.g 2 18 2)) (.s 10 14) (.g 10 10 2))) (.g 14 14 2)) (.n 4 (.n 14 (.n
  10 (.s 4 10) (.n 16 (.s 4 12) (.s 10 16) (.n 38 (.n 52 (.s 14 38) (.s 24 28) (.g 16 16 2)) (.s
  10 28) (.g 2 16 2))) (.n 18 (.s 4 14) (.n 6 (.s 6 6) (.s 6 18) (.n 36 (.n 22 (.s 14 22) (.n 40
  (.s 4 36) (.s 18 22) (.g 10 10 2)) (.g 6 22 2)) (.s 18 18) (.g 6 10 2))) (.g 10 18 2))) (.s 14
  14) (.g 14 14 2)) (.s 4 24) (.g 4 4 4)) (.n 50 (.n 6 (.s 6 6) (.n 8 (.n 4 (.s 4 4) (.n 20 (.s 8
  12) (.s 4 20) (.n 42 (.s 8 42) (.n 16 (.s 8 8) (.s 16 26) (.n 38 (.s 12 38) (.s 4 38) (.g 2 16
  2))) (.g 2 20 2))) (.g 4 4 2)) (.n 4 (.n 16 (.s 4 12) (.s 8 8) (.n 52 (.n 38 (.s 12 38) (.n 64
  (.s 12 52) (.s 26 38) (.g 16 28 2)) (.g 2 16 2)) (.s 26 26) (.g 16 16 2))) (.s 4 4) (.g 4 4 2))
  (.n 20 (.n 30 (.s 20 30) (.s 6 24) (.g 2 8 2)) (.s 6 20) (.g 8 20 2))) (.g 2 6 2)) (.s 24 26)
  (.g 2 28 2))) (.g 2 26 2)

def tree12_104_87 : Tree :=
  .n 28 (.n 14 (.s 14 14) (.n 10 (.n 18 (.s 10 18) (.n 4 (.n 8 (.s 4 4) (.n 16 (.n 26 (.s 10 16)
  (.s 8 18) (.g 2 26 2)) (.s 8 8) (.g 12 16 2)) (.g 8 12 2)) (.s 4 14) (.g 4 4 4)) (.g 2 18 2))
  (.s 10 14) (.g 10 10 2)) (.g 14 14 2)) (.n 4 (.n 14 (.n 8 (.s 4 4) (.n 10 (.s 4 10) (.n 18 (.s 4
  14) (.s 8 10) (.g 2 18 2)) (.g 10 10 2)) (.g 8 12 2)) (.s 14 14) (.g 14 14 2)) (.s 4 24) (.g 4 4
  4)) (.n 20 (.n 10 (.s 10 10) (.n 14 (.n 34 (.s 14 20) (.s 10 24) (.g 2 12 2)) (.s 10 14) (.g 14
  14 2)) (.g 10 10 2)) (.n 4 (.n 10 (.n 8 (.s 4 4) (.n 6 (.s 4 6) (.n 14 (.s 4 10) (.s 6 8) (.g 14
  14 2)) (.g 2 6 2)) (.g 8 12 2)) (.s 10 10) (.g 10 10 2)) (.s 4 20) (.g 4 4 2)) (.n 34 (.n 68 (.s
  34 34) (.n 44 (.n 10 (.s 10 34) (.n 14 (.n 78 (.s 34 44) (.s 10 68) (.n 30 (.s 14 30) (.n 6 (.n
  38 (.s 6 38) (.s 30 38) (.g 20 38 2)) (.s 6 24) (.g 2 6 2)) (.g 28 30 2))) (.s 10 14) (.g 14 14
  2)) (.g 10 10 2)) (.s 24 44) (.g 12 12 2)) (.g 20 28 2)) (.n 10 (.n 68 (.n 3 (.n 6 (.s 3 3) (.n
  18 (.n 8 (.s 8 10) (.n 4 (.n 14 (.s 4 10) (.s 6 8) (.g 14 14 2)) (.s 4 4) (.g 4 4 2)) (.g 8 12
  2)) (.s 6 18) (.g 2 18 2)) (.g 2 6 2)) (.n 6 (.n 4 (.s 4 6) (.n 16 (.s 6 10) (.n 8 (.n 18 (.s 8
  10) (.s 16 18) (.g 2 18 2)) (.s 4 4) (.g 8 12 2)) (.g 12 16 2)) (.g 4 4 2)) (.s 3 3) (.g 2 6 2))
  (.n 17 (.n 78 (.s 10 68) (.n 7 (.s 7 10) (.n 51 (.s 17 51) (.n 44 (.n 54 (.s 10 44) (.s 24 54)
  (.g 12 12 3)) (.s 7 44) (.g 12 12 2)) (.g 3 28 2)) (.g 3 7 3)) (.g 20 28 3)) (.s 17 17) (.g 3 17
  2))) (.s 34 34) (.g 20 28 2)) (.s 10 24) (.g 10 10 2)) (.g 2 12 2)))

def tree12_104 : Tree :=
  (.n 2 tree12_104_35 tree12_104_71 (.n 24 tree12_104_79 (.n 48 (.n 12 tree12_104_81 (.s 12 12)
  tree12_104_85) (.s 24 24) (.n 12 tree12_104_86 (.s 12 12) (.n 40 (.n 80 (.s 40 40) (.n 4 (.n 44
  (.s 4 40) (.n 20 (.s 20 20) (.s 20 24) (.n 8 (.s 4 4) (.n 16 (.n 52 (.n 36 (.s 4 36) (.s 8 36)
  (.n 68 (.s 16 52) (.s 24 44) (.g 12 36 2))) (.s 8 44) (.g 12 20 2)) (.s 8 8) (.g 12 16 2)) (.g 8
  20 2))) (.g 12 12 2)) (.n 20 (.s 20 20) (.s 4 20) (.n 8 (.n 16 (.s 8 8) (.n 32 (.s 8 32) (.s 16
  16) (.n 64 (.n 84 (.n 42 (.s 42 42) (.n 44 (.s 40 44) (.n 26 (.n 60 (.n 14 (.s 14 26) (.n 10 (.n
  54 (.s 10 54) (.n 70 (.s 10 60) (.s 16 54) (.g 2 48 2)) (.g 2 32 2)) (.s 4 10) (.g 2 10 2)) (.g
  14 14 2)) (.s 16 44) (.g 20 20 2)) (.s 16 26) (.g 2 26 2)) (.g 12 12 2)) (.g 2 20 2)) (.s 4 80)
  (.g 32 32 2)) (.s 16 64) (.g 12 32 2))) (.g 12 16 2)) (.s 4 4) (.g 8 20 2))) (.g 4 4 4)) (.g 12
  48 2)) (.n 16 (.n 80 (.n 64 (.s 16 64) (.s 24 40) (.n 32 (.s 16 16) (.n 8 (.s 8 8) (.s 8 24) (.n
  20 (.n 4 (.s 4 16) (.n 36 (.s 16 20) (.s 4 32) (.g 8 8 2)) (.g 4 4 4)) (.s 20 20) (.g 8 20 2)))
  (.g 12 32 2))) (.s 40 40) (.g 12 48 2)) (.s 16 24) (.g 12 16 2)) tree12_104_87))) (.g 2 2 2)))

def tree10_85_0 : Tree :=
  .n 58 (.n 60 (.s 2 58) (.n 50 (.s 8 50) (.s 10 50) (.n 5 (.n 56 (.s 2 56) (.s 4 56) (.n 3 (.s 2
  3) (.s 1 3) (.n 13 (.s 5 8) (.n 16 (.s 8 8) (.n 29 (.s 29 29) (.s 13 16) (.g 3 29 3)) (.g 16 16
  3)) (.g 13 13 3)))) (.s 1 4) (.g 5 5 5))) (.g 6 6 6)) (.n 3 (.n 5 (.s 2 3) (.s 1 4) (.n 59 (.n
  51 (.s 8 51) (.n 50 (.n 52 (.s 2 50) (.s 1 51) (.g 6 6 5)) (.s 1 50) (.g 5 5 5)) (.g 5 6 5)) (.s
  1 58) (.g 5 6 6))) (.s 1 3) (.n 54 (.n 57 (.n 62 (.s 8 54) (.s 4 58) (.n 11 (.n 19 (.s 8 11) (.n
  59 (.s 2 57) (.s 1 58) (.n 5 (.n 7 (.s 2 5) (.n 9 (.s 2 9) (.s 1 9) (.n 68 (.s 11 57) (.s 10 58)
  (.n 17 (.n 38 (.n 22 (.s 5 17) (.n 36 (.s 2 36) (.s 22 36) (.g 3 9 3)) (.g 22 22 3)) (.s 19 19)
  (.g 6 38 3)) (.s 7 10) (.g 3 17 6)))) (.g 7 7 6)) (.s 1 4) (.g 5 6 6))) (.g 19 19 3)) (.s 1 10)
  (.g 3 11 6))) (.s 1 57) (.g 3 6 6)) (.s 4 54) (.g 3 3 6))) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 7
  (.s 2 5) (.n 17 (.n 9 (.s 8 9) (.s 1 9) (.n 25 (.s 8 17) (.n 15 (.s 2 15) (.s 10 15) (.n 19 (.s
  2 17) (.n 12 (.s 5 12) (.s 7 12) (.n 22 (.s 5 17) (.n 14 (.n 31 (.s 14 17) (.n 30 (.n 60 (.s 30
  30) (.n 85 (.n 32 (.s 2 30) (.s 1 31) (.n 59 (.n 68 (.s 17 68) (.n 71 (.s 14 71) (.n 69 (.n 75
  (.n 78 (.n 39 (.s 30 39) (.n 38 (.s 8 30) (.s 1 38) (.n 77 (.s 2 75) (.n 26 (.s 26 59) (.s 1 25)
  (.n 76 (.s 2 76) (.s 1 76) (.g 26 26 3))) (.g 15 38 3))) (.g 3 12 3)) (.s 7 71) (.g 15 15 6))
  (.s 4 71) (.g 12 15 6)) (.s 1 68) (.g 6 15 6)) (.g 15 32 3)) (.g 12 32 3)) (.s 1 59) (.g 3 32
  3))) (.s 25 60) (.g 3 58 3)) (.g 3 9 6)) (.s 1 30) (.g 3 3 3)) (.g 3 31 3)) (.s 4 10) (.n 41 (.n
  50 (.n 33 (.s 8 33) (.n 52 (.s 2 50) (.s 19 33) (.g 14 14 3)) (.g 3 6 3)) (.s 25 25) (.g 12 14
  3)) (.s 19 22) (.g 3 14 3))) (.g 12 22 3))) (.g 15 19 3))) (.g 9 25 3))) (.s 7 10) (.g 17 17 3))
  (.g 3 7 6))) (.s 1 4) (.g 5 5 6))

def tree10_85_1 : Tree :=
  .n 36 (.n 44 (.s 8 36) (.n 45 (.s 5 40) (.s 1 44) (.n 18 (.s 18 18) (.n 72 (.s 36 36) (.n 48 (.s
  8 40) (.s 4 44) (.n 14 (.n 12 (.s 2 12) (.n 30 (.n 28 (.s 2 28) (.s 28 44) (.n 62 (.n 76 (.s 14
  62) (.s 4 72) (.n 26 (.s 14 26) (.s 18 26) (.g 26 26 3))) (.s 18 44) (.g 10 28 3))) (.s 12 18)
  (.g 3 3 3)) (.g 12 12 3)) (.s 4 14) (.g 10 14 3))) (.g 3 45 3)) (.g 3 18 3))) (.g 10 10 3)) (.n
  37 (.n 32 (.s 5 32) (.s 4 32) (.n 35 (.s 2 35) (.s 1 35) (.n 7 (.s 2 5) (.n 6 (.s 2 6) (.s 1 6)
  (.n 29 (.s 8 29) (.s 7 29) (.n 80 (.s 40 40) (.n 44 (.n 81 (.s 37 44) (.s 1 80) (.n 22 (.s 22
  22) (.n 23 (.n 60 (.s 23 37) (.n 61 (.n 56 (.s 5 56) (.s 4 56) (.g 3 29 3)) (.s 1 60) (.g 3 10
  6)) (.g 6 6 6)) (.s 1 22) (.g 10 23 6)) (.g 22 35 3))) (.s 36 44) (.g 10 10 3)) (.g 3 29 6))))
  (.n 38 (.s 2 38) (.n 76 (.n 39 (.s 2 37) (.s 1 38) (.n 74 (.s 2 74) (.s 36 38) (.n 18 (.n 19 (.s
  18 19) (.s 19 19) (.n 6 (.s 2 6) (.n 12 (.n 30 (.s 12 18) (.s 6 30) (.g 3 3 3)) (.s 6 6) (.g 3
  12 3)) (.g 7 19 6))) (.s 18 18) (.g 18 32 3)))) (.s 38 38) (.g 10 10 7)) (.g 7 7 3))))) (.s 1
  36) (.g 3 10 3)) (.n 6 (.s 2 6) (.n 7 (.s 2 5) (.s 1 6) (.n 38 (.s 2 38) (.n 34 (.n 37 (.n 44
  (.n 32 (.s 2 32) (.s 6 32) (.n 42 (.s 2 40) (.s 4 38) (.n 39 (.s 2 37) (.s 1 38) (.n 12 (.n 9
  (.n 11 (.s 2 9) (.n 15 (.n 59 (.s 15 44) (.n 17 (.s 2 15) (.s 6 11) (.n 48 (.s 8 40) (.s 11 48)
  (.g 7 17 3))) (.g 3 32 3)) (.s 4 11) (.g 3 15 3)) (.g 7 11 3)) (.n 15 (.n 30 (.s 15 15) (.n 59
  (.s 15 44) (.n 13 (.s 2 13) (.s 4 9) (.n 50 (.n 62 (.s 12 50) (.n 29 (.s 5 29) (.s 1 29) (.n 56
  (.s 12 44) (.s 6 56) (.g 3 29 3))) (.g 3 3 7)) (.s 9 50) (.g 13 13 3))) (.g 3 32 3)) (.g 3 3 3))
  (.s 6 9) (.g 3 15 3)) (.g 3 9 3)) (.s 6 6) (.g 3 12 3))))) (.s 6 38) (.g 10 10 3)) (.s 1 37) (.g
  3 10 3)) (.s 4 34) (.g 3 7 3)) (.g 7 7 3))) (.g 6 6 3))

def tree10_85_2 : Tree :=
  .n 3 (.s 2 3) (.s 1 3) (.n 40 tree10_85_1 (.n 44 (.n 36 (.s 8 36) (.s 4 36) (.n 6 (.s 2 6) (.n
  39 (.s 5 39) (.s 1 39) (.n 7 (.s 2 5) (.s 1 6) (.n 34 (.n 46 (.s 2 44) (.s 6 40) (.n 9 (.n 11
  (.s 2 9) (.n 15 (.n 19 (.s 15 19) (.n 30 (.s 15 15) (.s 11 19) (.g 3 3 3)) (.g 3 19 3)) (.s 4
  11) (.g 7 15 3)) (.g 11 11 3)) (.n 15 (.n 19 (.s 15 19) (.n 30 (.s 15 15) (.n 38 (.n 11 (.n 70
  (.n 76 (.s 38 38) (.n 62 (.s 8 62) (.n 77 (.n 66 (.s 11 66) (.s 4 62) (.g 3 39 3)) (.s 1 76) (.g
  7 46 3)) (.g 3 3 7)) (.g 10 10 7)) (.s 30 40) (.g 7 39 3)) (.s 11 19) (.g 11 11 3)) (.s 19 19)
  (.g 7 7 3)) (.g 3 3 3)) (.g 3 19 3)) (.s 6 9) (.g 7 15 3)) (.g 3 9 3))) (.s 6 34) (.g 3 7 3))))
  (.g 6 6 3))) (.s 4 40) (.g 10 10 3)) (.n 6 (.s 2 6) (.n 13 (.s 5 8) (.n 7 (.s 2 5) (.s 1 6) (.n
  9 (.n 14 (.s 5 9) (.s 1 13) (.n 17 (.s 8 9) (.s 4 13) (.n 30 (.n 38 (.s 8 30) (.n 76 (.n 67 (.s
  9 67) (.n 71 (.s 5 71) (.s 4 67) (.g 7 40 3)) (.g 3 40 3)) (.s 38 38) (.g 3 17 7)) (.g 7 7 3))
  (.n 34 (.n 26 (.s 8 26) (.s 4 26) (.n 60 (.n 51 (.s 9 51) (.n 52 (.s 8 52) (.s 1 51) (.g 14 14
  3)) (.g 10 17 3)) (.s 30 30) (.g 10 26 3))) (.s 4 30) (.g 3 7 3)) (.g 3 3 3)))) (.s 4 9) (.g 7 9
  3))) (.g 3 13 3)) (.g 6 10 3)))

def tree10_85_3 : Tree :=
  .n 65 (.s 3 65) (.n 76 (.s 8 68) (.s 6 70) (.n 71 (.s 3 68) (.s 1 70) (.n 9 (.s 2 7) (.n 13 (.n
  18 (.n 21 (.s 3 18) (.n 26 (.s 8 18) (.n 55 (.s 13 55) (.n 77 (.s 13 64) (.n 31 (.s 13 18) (.n
  50 (.s 18 50) (.n 82 (.s 18 64) (.n 20 (.s 2 18) (.s 1 20) (.n 75 (.s 7 68) (.n 81 (.s 13 68)
  (.s 1 81) (.n 36 (.s 18 18) (.n 25 (.s 7 18) (.s 1 25) (.n 34 (.s 34 34) (.s 16 34) (.n 79 (.n
  84 (.n 57 (.s 7 57) (.s 21 36) (.n 12 (.n 80 (.s 12 68) (.n 62 (.s 2 62) (.s 26 36) (.n 17 (.n
  85 (.s 17 68) (.n 14 (.s 2 12) (.s 14 36) (.n 22 (.n 27 (.n 59 (.n 69 (.n 74 (.n 19 (.s 2 17)
  (.s 19 31) (.n 73 (.n 78 (.n 24 (.s 2 22) (.s 24 26) (.n 83 .k (.s 1 82) (.g 19 24 5))) (.s 1
  77) (.g 19 19 5)) (.s 4 73) (.g 14 19 5))) (.s 1 74) (.g 14 20 5)) (.s 1 69) (.g 14 15 5)) (.s 1
  59) (.g 5 14 5)) (.s 1 26) (.g 14 27 5)) (.s 1 21) (.g 14 22 5))) (.g 20 25 5)) (.s 1 16) (.g 5
  17 5))) (.g 15 25 5)) (.s 1 11) (.g 5 12 5))) (.s 9 75) (.g 10 34 5)) (.s 4 75) (.g 5 34 5))))
  (.g 5 36 5))) (.g 15 20 5))) (.g 10 32 5)) (.g 5 5 5)) (.g 5 31 5)) (.g 5 32 5)) (.g 5 10 5))
  (.g 5 26 5)) (.g 5 21 5)) (.s 9 9) (.g 18 18 5)) (.s 4 9) (.g 13 13 5)) (.n 17 (.n 81 (.s 17 64)
  (.s 11 70) (.g 9 32 5)) (.s 1 16) (.g 9 17 5))))) (.g 10 15 5)

def tree10_85_4 : Tree :=
  .n 13 (.n 72 (.s 8 64) (.n 36 (.s 18 18) (.s 36 36) (.n 66 (.s 2 64) (.s 6 66) (.n 11 (.s 2 11)
  (.n 16 (.s 2 16) (.n 71 (.s 7 64) (.s 1 71) (.n 26 (.s 8 18) (.n 25 (.s 7 18) (.s 1 25) (.n 3
  (.n 32 (.s 32 32) (.s 6 26) (.n 77 (.s 13 64) (.n 82 (.s 18 64) (.n 81 (.n 17 (.s 17 64) (.s 1
  16) (.n 62 (.s 2 62) (.n 74 (.s 7 74) (.n 75 (.n 73 (.s 2 73) (.s 1 72) (.n 28 (.n 83 (.s 2 81)
  (.s 1 82) (.n 31 (.s 3 28) (.s 31 31) (.n 12 (.n 76 (.s 12 64) (.s 1 76) (.g 5 31 5)) (.s 1 11)
  (.g 12 31 5)))) (.s 14 14) (.g 5 28 5))) (.s 1 74) (.g 10 25 5)) (.g 17 17 5)) (.g 5 17 5))) (.s
  1 81) (.g 5 36 5)) (.g 10 32 5)) (.g 5 32 5))) (.s 1 3) (.g 3 25 5))) (.g 5 26 5))) (.g 10 16
  5)) (.g 11 15 5)))) (.n 16 (.s 2 16) (.n 17 (.n 22 (.n 30 (.s 8 22) (.s 14 16) (.n 3 (.n 32 (.s
  32 32) (.s 16 16) (.n 77 (.s 13 64) (.n 82 (.s 18 64) (.n 61 (.s 3 61) (.s 16 61) (.n 11 (.s 2
  11) (.n 27 (.n 81 (.s 17 64) (.s 1 81) (.n 9 (.s 2 7) (.n 36 (.s 18 18) (.n 23 (.n 50 (.s 23 27)
  (.s 14 36) (.g 5 5 5)) (.s 9 14) (.g 5 23 5)) (.g 5 36 5)) (.g 9 32 5))) (.s 11 16) (.g 5 27 5))
  (.g 10 11 5))) (.g 10 32 5)) (.g 5 32 5))) (.s 1 3) (.g 3 3 3))) (.s 6 16) (.g 10 22 5)) (.s 1
  16) (.g 15 17 5)) (.g 16 16 5))) (.s 1 13) (.g 13 15 5)

def tree10_85_5 : Tree :=
  .n 78 (.n 70 (.s 8 70) (.n 75 (.s 3 75) (.n 80 (.s 2 78) (.n 56 (.s 22 56) (.s 14 56) (.n 11 (.s
  3 8) (.n 27 (.n 66 (.s 12 66) (.s 4 66) (.n 13 (.n 71 (.s 7 71) (.s 1 70) (.n 26 (.s 13 13) (.n
  76 (.s 2 76) (.s 1 75) (.n 18 (.n 31 (.s 13 18) (.n 60 (.s 18 60) (.n 50 (.n 81 (.s 3 78) (.s 1
  80) (.n 36 (.s 18 18) (.n 55 (.n 34 (.s 7 27) (.s 26 34) (.n 79 (.n 23 (.s 23 27) (.s 4 19) (.n
  73 (.s 18 55) (.n 32 (.s 18 32) (.s 1 31) (.n 77 (.s 2 77) (.s 4 73) (.g 5 32 5))) (.g 10 23
  5))) (.s 1 79) (.g 5 34 5))) (.s 19 36) (.g 5 10 5)) (.g 5 36 5))) (.s 19 31) (.g 5 5 5)) (.g 5
  15 5)) (.g 5 31 5)) (.s 1 18) (.g 18 18 5))) (.g 5 26 5))) (.s 1 13) (.g 13 13 5))) (.s 11 16)
  (.g 5 27 5)) (.g 5 11 5))) (.g 10 30 5)) (.g 5 30 5)) (.g 5 25 5)) (.n 39 (.s 17 22) (.s 39 39)
  (.n 84 (.n 62 (.s 22 62) (.s 16 62) (.n 11 (.s 3 8) (.n 27 (.n 82 (.s 2 82) (.s 1 82) (.n 13 (.n
  21 (.s 8 13) (.n 37 (.n 50 (.s 13 37) (.n 74 (.s 37 37) (.s 4 74) (.n 29 (.s 2 27) (.s 21 29)
  (.g 5 29 5))) (.g 5 5 5)) (.s 16 21) (.g 5 37 5)) (.g 21 21 5)) (.s 1 13) (.n 29 (.s 2 27) (.n
  58 (.n 50 (.s 8 50) (.n 66 (.s 8 58) (.s 16 50) (.g 13 13 5)) (.g 5 5 5)) (.s 29 29) (.g 5 13
  5)) (.g 13 29 5)))) (.s 11 16) (.g 5 27 5)) (.g 11 11 5))) (.s 1 83) (.g 5 39 5))) (.n 13 (.n 23
  (.n 33 (.n 50 (.s 17 33) (.n 55 (.s 22 33) (.n 31 (.s 2 31) (.s 19 31) (.n 34 (.s 12 22) (.s 16
  34) (.n 79 (.n 76 (.s 3 76) (.n 60 (.n 27 (.s 27 33) (.n 56 (.s 23 33) (.s 1 55) (.n 11 (.s 2
  11) (.s 11 16) (.g 5 11 5))) (.g 5 27 5)) (.s 16 60) (.g 5 15 5)) (.g 5 31 5)) (.s 4 79) (.g 5
  34 5)))) (.g 5 10 5)) (.g 5 5 5)) (.s 14 19) (.g 5 33 5)) (.s 4 19) (.g 15 23 5)) (.s 1 13) (.g
  13 25 5))

def tree10_85_6 : Tree :=
  .n 83 (.n 75 (.s 8 75) (.n 80 (.s 3 80) (.n 71 (.s 12 71) (.s 4 71) (.n 7 (.n 16 (.s 8 8) (.n 19
  (.s 7 12) (.n 81 (.s 2 81) (.s 1 80) (.n 76 (.s 7 76) (.s 1 75) (.n 18 (.n 26 (.s 8 18) (.n 36
  (.s 18 18) (.n 50 (.n 55 (.n 32 (.s 18 32) (.s 4 32) (.n 62 (.s 7 55) (.s 26 36) (.n 17 (.n 28
  (.s 28 55) (.s 9 19) (.n 13 (.n 73 (.s 18 55) (.n 31 (.s 13 18) (.n 77 (.n 60 (.s 17 60) (.n 29
  (.s 12 17) (.s 29 31) (.n 74 (.s 3 74) (.s 1 73) (.g 5 29 5))) (.g 5 15 5)) (.s 4 73) (.g 5 32
  5)) (.g 5 31 5)) (.g 5 28 5)) (.s 1 13) (.g 13 28 5))) (.s 1 16) (.g 5 17 5)))) (.s 19 36) (.g 5
  10 5)) (.s 14 36) (.g 5 5 5)) (.g 5 36 5)) (.g 5 26 5)) (.s 1 18) (.g 18 18 5)))) (.g 5 19 5))
  (.g 15 16 5)) (.s 1 6) (.g 5 10 7))) (.g 20 20 5)) (.g 15 20 5)) (.n 72 (.n 60 (.s 12 60) (.n 70
  (.s 2 70) (.n 75 (.s 3 72) (.n 80 (.s 8 72) (.n 69 (.s 3 69) (.s 1 69) (.n 24 (.s 12 12) (.n 74
  (.s 2 72) (.s 1 74) (.n 84 (.s 12 72) (.s 1 83) (.n 36 (.s 36 36) (.s 24 36) (.n 81 (.n 79 (.s 2
  79) (.s 1 79) (.n 11 (.s 3 8) (.n 17 (.n 22 (.n 39 (.s 17 22) (.n 50 (.s 22 50) (.s 11 39) (.g 5
  5 5)) (.g 5 39 5)) (.s 11 11) (.g 22 22 5)) (.s 6 11) (.g 17 17 5)) (.n 28 (.n 56 (.s 28 28) (.s
  4 56) (.g 5 11 5)) (.s 4 24) (.g 11 28 5)))) (.s 1 80) (.g 5 36 5))))) (.g 5 24 5))) (.g 20 20
  5)) (.g 15 20 5)) (.g 10 20 5)) (.g 5 15 5)) (.n 11 (.s 3 8) (.s 11 72) (.n 66 (.n 71 (.n 58 (.s
  8 58) (.s 14 58) (.n 7 (.n 69 (.s 2 69) (.s 14 69) (.n 24 (.s 12 12) (.n 78 (.s 7 71) (.s 6 72)
  (.n 33 (.s 33 33) (.s 9 24) (.g 5 33 5))) (.g 5 24 5))) (.s 1 6) (.g 7 11 5))) (.s 1 71) (.g 11
  20 5)) (.s 6 66) (.g 11 15 5))) (.n 16 (.s 8 8) (.n 17 (.n 22 (.n 19 (.s 2 17) (.n 25 (.s 3 22)
  (.s 6 19) (.n 7 (.n 30 (.s 8 22) (.s 14 16) tree10_85_5) (.s 1 6) (.g 7 25 5))) (.g 5 19 5)) (.s
  6 16) (.g 10 22 5)) (.s 1 16) (.g 15 17 5)) (.g 16 16 5))) (.n 7 (.n 23 (.n 28 (.n 19 (.s 7 12)
  (.n 33 (.n 38 (.n 50 (.s 12 38) (.n 25 (.s 2 23) (.s 6 19) (.n 18 (.n 31 (.s 2 31) (.s 19 31)
  (.n 76 (.s 38 38) (.n 56 (.s 18 38) (.s 6 50) (.n 11 (.s 3 8) (.n 65 (.n 26 (.s 2 26) (.s 26 50)
  (.n 71 (.s 33 38) (.n 60 (.n 67 (.s 2 65) (.s 4 67) (.n 22 (.s 22 38) (.s 11 11) (.g 5 22 5)))
  (.s 11 60) (.g 5 15 5)) (.g 5 26 5))) (.s 11 65) (.g 5 20 5)) (.g 5 11 5))) (.g 5 31 5))) (.s 1
  18) (.g 18 25 5))) (.g 5 5 5)) (.s 19 19) (.g 5 38 5)) (.s 14 19) (.g 10 33 5)) (.g 5 19 5)) (.s
  14 14) (.g 15 28 5)) (.s 9 14) (.g 20 23 5)) (.s 1 6) (.g 7 20 7))

def tree10_85_7 : Tree :=
  .n 64 (.n 68 (.n 60 (.s 8 60) (.n 56 (.s 8 56) (.s 4 56) (.n 6 (.s 2 6) (.n 66 (.s 2 64) (.s 6
  60) (.n 7 (.n 16 (.s 8 8) (.n 15 (.s 7 8) (.s 1 15) (.n 70 (.s 2 68) (.n 32 (.s 32 32) (.s 16
  16) (.n 3 (.n 11 (.s 3 8) tree10_85_3 (.g 5 11 5)) (.s 1 3) (.g 3 5 3))) (.g 15 15 5))) (.g 10
  16 5)) (.s 1 6) (.g 5 5 7))) (.g 6 10 5))) (.g 10 10 5)) (.n 72 (.s 8 64) (.s 4 68) (.n 16 (.s 8
  8) (.n 32 (.s 32 32) (.s 16 16) (.n 3 (.n 67 (.s 3 64) (.s 1 67) (.n 17 (.n 15 (.s 2 15) (.s 1
  15) (.n 12 (.n 34 (.s 17 17) (.s 34 34) (.n 84 (.n 82 (.s 2 82) (.n 52 (.s 12 52) (.s 16 52) (.n
  6 (.s 2 6) (.n 7 (.n 77 (.s 7 77) (.n 66 (.s 2 64) (.s 16 66) (.n 11 (.s 3 8) (.n 79 (.n 81 (.s
  2 79) (.s 1 81) (.n 9 (.s 2 7) (.s 9 68) (.g 9 32 5))) (.s 11 68) (.g 5 34 5)) (.g 11 15 5)))
  (.g 5 32 5)) (.s 1 6) (.g 5 7 5)) (.g 6 6 5))) (.g 10 32 5)) (.s 16 68) (.g 10 34 5))) (.s 4 12)
  (.g 12 15 5))) (.s 1 16) (.g 10 17 5))) (.s 1 3) (.g 3 5 3))) (.g 16 16 5))) (.n 6 (.s 2 6) (.n
  7 (.n 14 (.s 7 7) (.n 18 (.n 15 (.s 7 8) (.s 1 14) tree10_85_4) (.s 4 14) (.g 10 18 5)) (.g 14
  14 5)) (.s 1 6) (.g 5 7 7)) (.g 10 10 6))) (.n 60 (.n 68 (.s 8 60) (.s 4 64) (.n 6 (.s 2 6) (.n
  7 (.n 14 (.s 7 7) (.n 18 (.n 50 (.n 58 (.s 2 58) (.s 6 58) (.n 13 (.n 9 (.s 2 7) (.n 55 (.n 15
  (.s 2 13) (.s 1 14) (.n 3 (.n 70 (.n 78 (.s 8 70) (.s 14 64) (.n 28 (.n 32 (.s 18 32) (.s 32 32)
  (.n 77 (.s 7 70) (.n 83 (.s 13 70) (.s 6 77) (.n 11 (.s 2 11) (.n 12 (.n 19 (.s 7 12) (.n 38 (.s
  12 38) (.s 19 19) (.g 5 38 5)) (.g 19 19 5)) (.s 1 11) (.n 26 (.s 2 26) (.n 31 (.s 3 28) (.n 57
  (.s 2 55) (.s 26 31) (.g 5 12 5)) (.g 12 31 5)) (.g 12 26 5))) (.g 11 32 5))) (.g 5 32 5))) (.s
  14 14) (.g 10 28 5))) (.s 6 64) (.g 15 15 5)) (.s 1 3) (.g 3 15 5))) (.s 9 55) (.g 5 10 5)) (.g
  9 9 5)) (.s 1 13) (.g 5 13 5))) (.s 14 50) (.g 5 5 5)) (.s 4 14) (.g 10 18 5)) (.g 14 14 5)) (.s
  1 6) (.g 5 7 7)) (.g 10 10 6))) (.s 4 60) (.g 10 10 5)) (.n 6 (.s 2 6) (.n 12 (.n 14 (.s 2 12)
  (.n 20 (.s 8 12) (.s 6 14) (.n 3 (.n 15 (.s 3 12) (.s 1 14) (.n 9 (.s 3 9) tree10_85_6 (.g 9 15
  5))) (.s 1 3) (.g 20 20 3))) (.g 10 14 5)) (.s 6 6) (.g 12 12 5)) (.g 6 10 6))

def tree10_85_8 : Tree :=
  .n 14 (.n 7 (.s 7 7) (.n 28 (.s 14 14) (.n 6 (.n 56 (.n 50 (.s 6 50) (.n 3 (.s 3 3) (.s 1 3) (.n
  32 (.n 46 (.s 14 32) (.s 4 46) (.g 3 3 5)) (.s 4 28) (.g 3 5 3))) (.g 5 5 5)) (.s 28 28) (.g 8 8
  5)) (.s 1 6) (.g 6 6 8)) (.g 8 28 5)) (.g 5 7 8)) (.n 18 (.n 28 (.n 56 (.s 28 28) (.n 10 (.s 10
  18) (.s 4 10) (.n 60 (.n 26 (.s 2 26) (.n 58 (.s 2 58) (.n 82 (.n 84 (.s 2 82) (.s 26 58) (.g 10
  10 8)) (.s 26 56) (.g 8 10 8)) (.g 8 10 5)) (.g 10 26 5)) (.s 4 56) (.g 10 10 5))) (.g 8 8 5))
  (.s 14 14) (.g 8 28 5)) (.s 4 14) (.g 18 18 5)) (.n 51 (.n 53 (.s 2 51) (.n 49 (.s 2 49) (.s 4
  49) (.n 3 (.n 6 (.s 3 3) (.n 59 (.n 56 (.s 3 56) (.n 62 (.s 3 59) (.s 6 56) (.g 8 14 5)) (.g 8 8
  5)) (.s 6 53) (.g 5 14 5)) (.g 14 14 6)) (.s 1 3) (.g 3 49 3))) (.g 5 8 5)) (.n 50 (.n 52 (.s 2
  50) (.s 1 51) (.n 3 (.n 6 (.s 3 3) (.n 53 (.s 3 50) (.n 59 (.n 56 (.s 3 56) (.n 62 (.s 3 59) (.s
  6 56) (.g 8 14 5)) (.g 8 8 5)) (.s 6 53) (.g 5 14 5)) (.g 5 8 5)) (.g 6 6 5)) (.s 1 3) (.g 14 14
  3))) (.s 1 50) (.g 5 5 5)) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 28 (.n 26 (.s
  2 26) (.n 56 (.s 28 28) (.n 22 (.n 50 (.s 22 28) (.s 6 50) (.g 5 5 5)) (.s 4 22) (.g 14 22 5))
  (.g 8 8 5)) (.g 10 26 5)) (.n 56 (.n 53 (.s 3 53) (.n 59 (.s 3 56) (.s 6 53) (.g 5 14 5)) (.g 5
  8 5)) (.s 28 28) (.g 8 8 5)) (.g 8 28 5))) (.s 1 6) (.g 5 7 8)) (.g 5 6 5)) (.s 1 3) (.g 3 8
  5)))

def tree10_85_9 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 35 (.n 30 (.s 5 30) (.n 40 (.s 5 35) (.n 70 (.s 35 35) (.s 30
  40) (.g 3 3 8)) (.g 8 8 3)) (.g 3 3 3)) (.n 70 (.n 75 (.s 5 70) (.n 40 (.n 30 (.s 30 40) (.n 65
  (.s 5 65) (.s 30 35) (.n 38 (.s 2 38) (.n 42 (.s 2 40) (.s 4 38) (.n 15 (.n 74 (.n 10 (.s 5 5)
  (.n 69 (.s 5 69) (.n 9 (.n 68 (.s 2 68) (.s 1 68) (.n 36 (.n 34 (.s 2 34) (.s 1 34) (.n 7 (.s 2
  5) (.n 76 (.s 2 74) (.s 1 75) (.n 6 (.s 6 9) (.s 1 6) (.g 6 6 8))) (.g 3 7 3))) (.s 1 35) (.g 8
  36 3))) (.s 1 9) (.g 9 9 3)) (.g 3 42 3)) (.g 8 10 3)) (.s 1 74) (.g 8 42 3)) (.s 15 15) (.g 3
  15 3))) (.g 3 38 3))) (.g 3 3 3)) (.s 35 40) (.g 8 8 3)) (.g 3 8 8)) (.s 35 35) (.g 3 3 8)) (.g
  3 8 3))) (.s 1 4) (.n 76 (.n 74 (.s 2 74) (.n 78 (.s 2 76) (.s 4 74) (.n 3 (.n 6 (.s 3 3) (.n 7
  (.n 80 (.n 9 (.s 2 7) (.n 73 (.s 3 73) (.s 1 73) (.n 10 (.s 3 7) (.s 1 9) (.n 82 (.s 2 80) (.n
  83 (.s 3 80) (.s 1 82) (.n 14 (.s 7 7) (.n 23 (.n 25 (.s 2 23) (.n 11 (.n 20 (.s 3 20) (.s 6 14)
  (.n 13 (.s 2 11) (.s 1 13) (.g 13 20 5))) (.s 11 14) (.g 8 11 8)) (.g 8 25 5)) (.s 9 14) (.g 10
  23 5)) (.g 5 14 8))) (.g 8 10 8)))) (.g 5 9 8)) (.s 6 74) (.g 8 8 8)) (.s 1 6) (.g 7 7 8)) (.g 6
  8 8)) (.s 1 3) (.n 37 (.n 70 (.n 33 (.s 33 37) (.n 34 (.n 32 (.s 2 32) (.s 1 32) (.g 3 5 3)) (.s
  1 33) (.g 5 5 3)) (.g 5 33 5)) (.s 4 70) (.g 3 3 8)) (.s 37 37) (.g 5 8 3)))) (.g 5 5 8)) (.n 77
  (.n 80 (.n 75 (.s 2 75) (.s 1 75) (.n 3 (.s 3 77) (.s 1 3) (.g 3 8 8))) (.s 4 76) (.g 8 8 8))
  (.s 1 76) (.g 5 8 8)) tree10_85_8)

def tree10_85_10 : Tree :=
  .n 12 (.n 10 (.s 2 10) (.n 24 (.s 12 12) (.n 6 (.s 6 6) (.s 4 6) (.n 20 (.n 14 (.s 2 12) (.s 4
  10) (.n 5 (.n 28 (.n 15 (.s 5 15) (.n 30 (.s 2 28) (.s 15 15) (.g 8 14 1)) (.g 1 6 1)) (.s 4 24)
  (.g 6 14 1)) (.s 5 5) (.g 1 5 1))) (.s 4 20) (.g 6 6 1))) (.g 8 8 1)) (.g 1 1 1)) (.n 24 (.n 22
  (.s 2 22) (.n 10 (.n 26 (.s 2 24) (.s 4 22) (.n 34 (.s 10 24) (.s 12 22) (.n 18 (.n 9 (.s 9 9)
  (.n 3 (.n 13 (.s 3 10) (.s 4 9) (.g 13 13 1)) (.s 3 9) (.g 1 1 3)) (.g 9 9 1)) (.s 4 18) (.g 8
  18 1)))) (.s 10 12) (.g 1 1 1)) (.n 6 (.n 3 (.s 3 3) (.n 7 (.n 13 (.s 6 7) (.n 17 (.s 7 17) (.s
  4 13) (.g 1 8 1)) (.g 1 13 1)) (.s 3 4) (.g 7 7 1)) (.n 26 (.s 2 24) (.n 30 (.s 6 24) (.s 4 26)
  (.g 3 3 3)) (.g 1 1 3))) (.s 6 6) (.g 6 8 1))) (.s 12 12) (.g 8 8 1)) (.n 14 (.n 28 (.s 14 14)
  (.n 24 (.n 32 (.n 10 (.s 10 14) (.n 18 (.s 14 18) (.s 10 18) (.n 38 (.s 14 24) (.s 10 28) (.g 12
  18 1))) (.g 1 1 1)) (.s 4 28) (.g 12 12 1)) (.s 4 24) (.g 8 8 1)) (.g 8 12 1)) (.n 10 (.n 28 (.n
  18 (.s 10 18) (.s 4 14) (.n 38 (.s 10 28) (.n 24 (.n 34 (.s 10 24) (.s 4 34) (.g 8 18 1)) (.s 14
  24) (.g 8 8 1)) (.g 12 18 1))) (.s 14 14) (.g 8 12 1)) (.s 4 10) (.g 1 1 1)) (.n 17 (.n 34 (.s
  17 17) (.n 30 (.n 28 (.s 2 28) (.n 32 (.s 2 30) (.s 4 28) (.g 12 12 1)) (.g 8 12 1)) (.s 4 30)
  (.g 8 14 1)) (.g 12 14 1)) (.n 34 (.n 32 (.s 2 32) (.n 36 (.s 2 34) (.s 4 32) (.g 14 14 1)) (.g
  12 12 1)) (.s 17 17) (.g 12 14 1)) (.g 1 8 1)))

def tree10_85_11 : Tree :=
  .n 6 (.n 25 (.s 6 19) (.s 5 20) (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.s 3 5) (.n 80 (.s 40 40) (.n 17
  (.s 2 17) (.s 3 17) (.n 85 (.n 66 (.s 19 66) (.n 61 (.n 65 (.n 79 (.s 6 79) (.s 1 79) (.n 83 (.s
  2 83) (.s 3 80) (.n 34 (.s 6 34) (.n 39 (.n 22 (.s 22 39) (.n 26 (.s 26 39) (.n 11 (.n 48 (.n 63
  (.s 2 61) (.s 3 63) (.n 14 (.n 47 (.s 14 47) (.n 67 (.s 2 65) (.s 1 66) (.n 50 (.s 2 48) (.s 3
  47) (.n 9 (.s 2 9) (.n 18 (.n 43 (.s 18 43) (.s 9 34) (.g 4 43 4)) (.s 9 9) (.g 17 18 4)) (.g 9
  9 4)))) (.g 4 47 4)) (.s 14 20) (.g 14 17 4))) (.s 22 26) (.g 8 8 4)) (.s 11 11) (.g 4 11 8))
  (.g 21 26 4)) (.g 22 25 4)) (.s 5 34) (.g 8 39 4)) (.g 17 34 4)))) (.s 1 65) (.g 8 25 4)) (.s 5
  61) (.g 4 25 4)) (.g 17 17 4)) (.s 5 80) (.g 4 17 8))) (.g 8 8 8))) (.n 38 (.s 2 38) (.n 39 (.n
  33 (.s 6 33) (.s 5 33) (.n 37 (.s 2 37) (.s 1 37) (.n 10 (.n 9 (.s 9 10) (.n 30 (.s 10 30) (.n
  49 (.s 10 39) (.n 60 (.n 68 (.n 66 (.s 2 66) (.n 58 (.s 2 58) (.s 9 49) (.n 17 (.s 2 17) (.s 17
  49) (.g 17 17 3))) (.g 21 21 3)) (.s 30 38) (.g 3 33 4)) (.s 30 30) (.g 3 33 3)) (.g 4 21 3))
  (.g 3 3 3)) (.g 4 9 3)) (.s 5 5) (.g 3 10 3)))) (.s 1 38) (.g 3 4 4)) (.g 3 3 4)))) (.s 1 5) (.n
  59 (.s 19 40) (.n 58 (.n 60 (.s 2 58) (.s 1 59) (.g 6 6 6)) (.s 1 58) (.g 4 6 6)) (.g 6 21 4))

def tree10_85_12 : Tree :=
  .n 5 (.n 10 (.s 5 5) (.s 10 10) (.n 6 (.n 46 (.s 6 40) (.n 45 (.s 5 40) (.s 1 45) (.n 3 (.s 2 3)
  (.n 17 (.s 2 17) (.s 3 17) (.n 66 (.n 59 (.s 19 40) (.n 26 (.s 26 40) (.s 20 26) (.n 79 (.n 81
  (.s 2 79) (.n 84 (.s 5 79) (.s 3 81) (.g 26 26 4)) (.g 4 45 4)) (.s 20 59) (.g 21 26 4))) (.g 10
  17 4)) (.s 20 46) (.g 17 17 4))) (.g 3 10 4))) (.g 4 10 4)) (.n 3 (.s 2 3) (.s 3 3) (.n 38 (.s 2
  38) (.n 32 (.n 37 (.s 5 32) (.s 1 37) (.g 3 10 3)) (.s 6 32) (.g 4 4 3)) (.g 4 10 3))) (.n 42
  (.s 2 40) (.n 59 (.s 19 40) (.n 62 (.n 60 (.s 2 60) (.s 1 59) (.g 6 6 6)) (.s 20 42) (.g 4 10
  6)) (.g 6 21 4)) (.g 4 6 4)))) tree10_85_11 (.n 42 (.s 2 40) (.n 41 (.n 22 (.s 19 22) (.s 20 22)
  (.n 84 (.n 59 (.s 19 40) (.n 65 (.s 19 65) (.n 43 (.s 2 41) (.s 1 42) (.n 79 (.n 80 (.s 40 40)
  (.n 81 (.s 2 79) (.s 1 80) (.n 45 (.n 44 (.s 40 44) (.n 36 (.n 9 (.s 9 36) (.n 48 (.s 36 48) (.n
  50 (.n 74 (.n 57 (.n 37 (.s 37 37) (.n 7 (.s 7 50) (.s 7 37) (.g 4 7 4)) (.g 4 37 5)) (.s 9 48)
  (.g 4 21 4)) (.s 9 65) (.g 21 21 4)) (.s 9 50) (.g 5 5 5)) (.g 4 4 5)) (.g 4 5 9)) (.s 36 44)
  (.g 5 36 5)) (.g 5 44 4)) (.s 20 45) (.g 4 45 4))) (.g 5 43 4)) (.s 20 59) (.g 4 43 4))) (.g 4
  21 5)) (.g 5 22 4)) (.s 42 42) (.g 22 22 5))) (.s 1 41) (.g 4 5 4)) (.g 5 5 4))

def tree10_85_13 : Tree :=
  .n 57 (.n 55 (.s 2 55) (.n 54 (.s 2 54) (.s 1 54) (.n 3 (.n 6 (.s 3 3) (.s 1 5) (.n 60 (.s 3 57)
  (.s 5 55) (.g 6 6 6))) (.n 17 (.s 17 40) (.s 3 17) (.n 58 (.s 2 56) (.s 3 55) (.n 6 (.n 8 (.s 2
  6) (.s 3 5) (.n 59 (.s 2 57) (.n 80 (.s 40 40) (.n 50 (.s 6 50) (.s 5 50) (.n 10 (.n 66 (.s 10
  56) (.n 7 (.n 14 (.s 7 7) (.s 14 66) (.g 4 14 4)) (.s 7 59) (.g 7 19 4)) (.g 17 17 4)) (.s 5 5)
  (.g 8 10 4))) (.g 8 8 8)) (.g 8 19 4))) (.s 1 5) (.g 4 6 6)))) (.g 3 19 4))) (.g 4 19 4)) (.n 58
  (.s 2 56) (.s 1 57) (.n 6 (.n 62 (.s 6 56) (.s 5 57) (.n 15 (.n 13 (.s 2 13) (.n 7 (.n 26 (.n 22
  (.s 7 15) (.n 11 (.s 11 15) (.s 11 11) (.g 11 19 4)) (.g 4 22 4)) (.s 13 13) (.g 4 26 4)) (.s 7
  13) (.g 7 19 4)) (.g 13 13 4)) (.s 5 15) (.g 15 15 4))) (.s 1 5) (.g 4 6 6))) (.n 6 (.n 21 (.n
  15 (.s 6 15) (.s 5 15) (.n 10 (.n 62 (.s 6 56) (.n 66 (.s 10 56) (.n 31 (.s 10 21) (.s 31 31)
  (.n 67 (.n 82 (.n 3 (.s 3 3) (.n 46 (.s 6 40) (.s 20 46) (.n 65 (.s 2 65) (.s 1 65) (.n 8 (.s 2
  6) (.s 3 5) (.n 17 (.n 71 (.n 72 (.s 10 72) (.n 80 (.s 2 80) (.n 7 (.s 7 10) (.n 18 (.n 55 (.n
  23 (.s 2 21) (.s 3 20) (.n 74 (.s 18 56) (.n 73 (.s 2 71) (.s 1 72) (.n 37 (.s 18 37) (.s 37 37)
  (.g 4 37 4))) (.g 19 23 4))) (.s 7 55) (.g 4 19 4)) (.s 18 62) (.g 15 18 4)) (.g 7 7 4)) (.g 8 8
  8)) (.g 4 4 8)) (.s 5 66) (.g 8 31 4)) (.s 3 17) (.g 8 17 4))))) (.g 3 4 3)) (.s 20 62) (.g 19
  31 4)) (.s 1 66) (.g 4 31 4))) (.g 15 19 4)) (.g 15 15 4)) (.s 5 5) (.g 10 15 4))) (.s 1 20) (.g
  4 21 4)) (.s 1 5) (.g 6 19 4))

def tree10_85_14 : Tree :=
  .n 5 (.n 10 (.s 5 5) (.s 10 10) (.n 6 (.n 46 (.s 6 40) (.n 45 (.s 5 40) (.s 1 45) (.n 3 (.s 2 3)
  (.n 7 (.s 2 5) (.n 8 (.s 2 6) (.s 1 7) (.n 80 (.s 40 40) (.n 81 (.n 79 (.s 2 79) (.s 1 79) (.n
  39 (.n 37 (.s 2 37) (.n 44 (.s 5 39) (.s 7 37) (.g 4 8 4)) (.g 10 37 4)) (.s 7 39) (.g 8 39 4)))
  (.s 1 80) (.g 4 45 4)) (.g 8 8 8))) (.n 43 (.n 49 (.s 6 43) (.s 3 46) (.g 7 10 4)) (.s 3 43) (.g
  4 7 4))) (.g 3 10 4))) (.g 4 10 4)) (.n 3 (.s 2 3) (.s 3 3) (.n 38 (.s 2 38) (.n 32 (.n 37 (.s 5
  32) (.s 1 37) (.g 3 10 3)) (.s 6 32) (.g 4 4 3)) (.g 4 10 3))) (.n 42 (.s 2 40) (.n 62 (.n 57
  (.s 5 57) (.n 56 (.n 58 (.s 2 56) (.s 1 57) (.g 4 6 6)) (.s 1 56) (.g 4 4 6)) (.g 6 19 4)) (.s
  20 42) (.g 4 10 6)) (.g 4 6 4)))) (.n 56 tree10_85_13 (.n 55 (.n 15 (.s 15 40) (.s 5 15) (.n 51
  (.n 57 (.s 2 55) (.s 1 56) (.n 6 (.n 10 (.n 21 (.n 61 (.s 6 55) (.s 5 56) (.n 25 (.n 76 (.s 21
  55) (.s 20 56) (.n 8 (.s 2 6) (.n 3 (.s 3 3) (.s 3 5) (.n 26 (.s 25 26) (.n 30 (.s 10 30) (.s 26
  30) (.g 3 3 3)) (.g 26 26 3))) (.g 4 8 8))) (.s 5 20) (.g 4 25 4))) (.s 1 20) (.g 4 21 4)) (.s 5
  5) (.g 10 15 4)) (.s 1 5) (.g 6 19 4))) (.s 5 51) (.g 4 15 4))) (.s 1 55) (.g 4 19 4)) (.n 6 (.n
  12 (.s 6 6) (.n 8 (.s 2 6) (.s 8 12) (.n 80 (.s 40 40) (.n 7 (.n 13 (.s 6 7) (.s 1 12) (.n 11
  (.n 81 (.n 70 (.s 11 70) (.n 58 (.n 64 (.s 6 58) (.n 59 (.n 48 (.s 11 48) (.n 53 (.s 6 53) (.s 5
  48) (.g 8 13 4)) (.g 8 8 4)) (.s 5 59) (.g 8 19 4)) (.g 13 19 4)) (.s 12 58) (.g 13 13 4)) (.g
  19 19 4)) (.s 1 80) (.g 4 13 8)) (.s 1 11) (.g 11 13 4))) (.s 5 7) (.n 17 (.n 75 (.n 46 (.s 6
  40) (.n 58 (.s 17 58) (.s 12 46) (.g 7 19 4)) (.g 7 7 4)) (.s 5 75) (.g 4 7 8)) (.s 5 12) (.g 7
  17 4))) (.g 8 8 8))) (.g 12 12 4)) (.s 1 5) (.g 4 4 6))) (.n 42 (.s 2 40) (.n 41 (.n 43 (.s 2
  41) (.s 1 42) (.n 80 (.s 40 40) (.n 79 (.n 38 (.s 2 38) (.s 38 42) (.n 82 (.s 41 41) (.n 83 (.n
  81 (.s 2 79) (.s 1 80) (.n 22 (.n 11 (.s 11 11) (.n 63 (.s 22 41) (.n 9 (.n 74 (.s 9 74) (.s 11
  63) (.g 4 38 4)) (.s 9 11) (.g 4 5 9)) (.g 4 19 5)) (.g 11 38 4)) (.s 20 22) (.g 19 22 5))) (.s
  1 82) (.g 5 38 5)) (.g 4 38 5))) (.s 1 79) (.g 4 43 4)) (.g 5 43 4))) (.s 1 41) (.g 4 5 4)) (.g
  5 5 4))

def tree10_85_15 : Tree :=
  .n 32 (.n 72 (.s 32 40) (.n 8 (.s 8 32) (.s 8 72) (.n 9 (.s 9 32) (.n 30 (.s 2 30) (.s 30 42)
  (.n 73 (.s 32 41) (.s 1 72) (.n 21 (.n 33 (.n 11 (.s 11 21) (.n 19 (.s 2 19) (.n 7 (.s 7 33) (.n
  6 (.n 3 (.s 3 3) (.n 45 (.n 13 (.s 13 32) (.n 29 (.n 31 (.s 2 29) (.s 11 31) (.n 14 (.n 18 (.s
  14 18) (.s 1 18) (.g 18 31 4)) (.s 1 13) (.g 14 31 4))) (.s 13 29) (.g 20 29 4)) (.g 4 13 8))
  (.s 3 42) (.g 4 45 4)) (.g 3 3 3)) (.s 1 6) (.g 6 43 4)) (.g 4 7 4)) (.g 19 30 4)) (.g 11 30 4))
  (.s 9 33) (.g 8 33 4)) (.s 21 21) (.g 20 21 4)))) (.g 4 9 8))) (.g 20 20 4)) (.n 74 (.n 33 (.s
  33 41) (.s 1 32) (.n 5 (.s 5 74) (.n 6 (.n 85 (.s 6 79) (.s 5 80) (.g 20 33 4)) (.s 1 5) (.g 6
  43 4)) (.g 4 33 5))) (.s 32 42) (.g 4 38 4)) (.n 84 (.n 5 (.s 5 79) (.n 6 (.n 3 (.s 3 3) (.n 45
  (.n 47 (.s 2 45) (.s 5 42) (.n 83 (.n 85 (.s 2 83) (.s 5 80) (.n 10 (.n 21 (.n 11 (.s 10 11) (.n
  15 (.s 6 15) (.n 8 (.s 2 6) (.s 3 5) (.n 44 (.s 40 44) (.n 29 (.n 33 (.n 7 (.s 7 33) (.n 31 (.s
  2 29) (.s 11 31) (.n 18 (.n 22 (.s 18 22) (.s 7 15) (.g 22 31 4)) (.s 3 15) (.g 18 31 4))) (.g 4
  7 4)) (.s 11 33) (.g 20 33 4)) (.s 15 29) (.g 20 29 4)) (.g 4 8 4))) (.g 15 38 4)) (.g 4 11 4))
  (.s 21 21) (.g 21 32 4)) (.s 5 5) (.g 10 43 4))) (.s 3 80) (.g 4 47 4))) (.s 3 42) (.g 4 45 4))
  (.g 4 4 3)) (.s 1 5) (.g 6 43 4)) (.g 5 32 5)) (.s 42 42) (.g 20 32 4))

def tree10_85_16 : Tree :=
  .n 77 (.n 79 (.s 2 77) (.s 1 79) (.n 43 (.n 3 (.s 3 40) (.n 41 (.s 2 41) (.s 1 41) (.n 6 (.n 45
  (.s 2 43) (.s 3 42) (.n 81 (.n 83 (.s 2 81) (.s 3 80) (.n 5 (.n 7 (.s 2 5) (.n 10 (.s 5 5) (.s 3
  7) (.g 10 41 4)) (.g 7 20 7)) (.n 10 (.n 47 (.n 7 (.s 7 40) (.n 8 (.s 2 6) (.s 1 7) (.n 39 (.n
  78 (.s 39 39) (.n 37 (.s 2 37) (.s 5 37) (.n 73 (.n 75 (.s 2 73) (.s 3 75) (.n 35 (.n 74 (.s 35
  39) (.n 12 (.s 2 10) (.s 5 7) (.n 84 (.n 11 (.s 11 73) (.n 44 (.s 40 44) (.n 31 (.n 21 (.s 10
  21) (.s 21 21) (.n 30 (.s 10 30) (.s 30 44) (.g 21 30 4))) (.s 11 31) (.g 12 31 4)) (.g 4 8 4))
  (.g 4 11 8)) (.s 42 42) (.g 8 12 8))) (.g 4 38 4)) (.s 7 35) (.g 8 35 4))) (.s 5 73) (.g 4 37
  4))) (.g 8 38 4)) (.s 3 39) (.g 8 39 4))) (.g 7 20 7)) (.s 5 42) (.g 4 47 4)) (.s 5 5) (.g 10 41
  4)) (.g 4 5 4))) (.s 1 80) (.g 4 45 4))) (.s 3 3) (.g 6 41 4))) (.g 3 3 4)) (.s 1 42) (.g 4 43
  4))) (.n 3 (.n 43 (.s 3 40) (.s 1 42) (.n 79 (.n 76 (.s 3 76) (.s 1 76) (.n 6 (.s 3 3) (.n 74
  (.n 72 (.s 2 72) (.n 8 (.n 81 (.s 2 79) (.s 1 80) (.n 11 (.s 3 8) (.n 22 (.n 24 (.s 2 22) (.n 5
  (.s 2 3) (.s 1 5) (.n 18 (.s 18 22) (.s 6 18) (.g 18 18 5))) (.g 20 24 4)) (.s 11 11) (.g 22 22
  4)) (.g 11 38 4))) (.s 8 72) (.g 4 8 8)) (.g 20 20 4)) (.s 6 74) (.g 4 38 4)) (.g 6 38 4))) (.s
  1 79) (.g 4 43 4))) (.s 3 77) (.g 3 3 4)) (.n 41 (.n 43 (.s 2 41) (.s 1 42) (.n 79 (.n 81 (.s 2
  79) (.s 1 80) tree10_85_15) (.s 1 79) (.g 4 43 4))) (.s 1 41) (.g 4 41 4))

def tree10_85_17 : Tree :=
  .n 39 (.n 41 (.s 2 39) (.s 3 41) (.n 77 (.n 81 (.n 79 (.s 2 77) (.s 1 78) (.n 43 (.n 7 (.s 7 77)
  (.n 75 (.s 2 75) (.s 3 75) (.n 83 (.s 2 81) (.s 1 82) (.n 10 (.n 47 (.n 5 (.s 5 5) (.n 74 (.s 10
  74) (.n 37 (.s 2 37) (.s 7 37) (.n 14 (.n 73 (.n 70 (.s 14 70) (.n 11 (.s 11 73) (.n 35 (.n 71
  (.s 2 71) (.s 1 70) (.n 12 (.s 2 10) (.s 1 11) (.n 49 (.s 2 47) (.s 5 44) (.n 30 (.s 10 30) (.s
  30 44) (.n 21 (.s 14 21) (.n 23 (.n 13 (.s 10 13) (.n 17 (.s 6 17) (.n 66 (.s 23 43) (.n 31 (.n
  27 (.n 26 (.s 14 26) (.s 5 21) (.n 62 (.s 23 39) (.n 63 (.s 10 63) (.s 1 62) (.n 16 (.s 2 14)
  (.s 1 16) (.n 33 (.s 2 31) (.s 11 33) (.n 18 (.n 69 (.n 15 (.s 15 69) (.n 65 (.s 18 47) (.s 1
  65) (.n 29 (.s 2 27) (.s 15 29) (.g 4 29 4))) (.g 15 16 4)) (.s 1 69) (.g 4 33 4)) (.s 1 17) (.g
  18 33 4))))) (.g 4 26 4))) (.s 17 27) (.g 12 27 4)) (.s 13 31) (.g 8 31 4)) (.g 4 30 4)) (.g 17
  30 4)) (.g 4 13 4)) (.s 21 23) (.g 20 23 4)) (.g 21 30 4)))))) (.s 35 35) (.g 8 35 4)) (.g 4 11
  8)) (.g 4 34 4)) (.s 1 73) (.g 4 37 4)) (.s 7 7) (.g 14 37 4))) (.g 4 38 4)) (.g 4 5 4)) (.s 3
  44) (.g 4 47 4)) (.s 3 7) (.g 10 41 4)))) (.g 7 8 8)) (.s 1 43) (.g 4 43 4))) (.s 1 80) (.g 8 41
  4)) (.s 1 77) (.g 4 41 4))) (.s 39 39) (.n 75 (.n 79 (.n 5 (.s 5 79) (.n 77 (.s 2 75) (.s 1 77)
  (.n 9 (.s 9 75) (.n 81 (.s 2 79) (.s 1 80) (.n 10 (.n 45 (.n 74 (.s 10 74) (.n 37 (.n 85 (.s 6
  79) (.s 3 82) (.n 14 (.n 70 (.s 14 70) (.n 73 (.s 2 73) (.s 1 73) (.n 47 (.s 2 45) (.s 3 44) (.n
  12 (.s 2 10) (.s 3 9) (.n 35 (.s 2 35) (.s 9 35) (.n 18 (.n 71 (.n 19 (.s 18 19) (.n 13 (.s 13
  71) (.n 25 (.n 11 (.s 11 14) (.n 15 (.s 10 15) (.n 29 (.n 30 (.s 10 30) (.s 11 19) (.n 23 (.s 2
  23) (.n 22 (.s 18 22) (.s 1 22) (.n 31 (.s 2 29) (.s 13 31) (.g 22 31 4))) (.g 23 30 4))) (.s 15
  29) (.g 12 29 4)) (.g 15 34 4)) (.g 4 11 4)) (.s 19 25) (.g 20 25 4)) (.g 4 13 8)) (.g 19 34 4))
  (.s 1 70) (.g 4 35 4)) (.s 9 9) (.g 18 35 4)))))) (.g 4 34 4)) (.s 5 9) (.g 14 39 4))) (.s 37
  37) (.g 8 37 4)) (.g 4 38 4)) (.s 1 44) (.g 4 45 4)) (.s 1 9) (.g 10 39 4))) (.g 4 9 8))) (.g 5
  5 4)) (.s 1 78) (.g 8 39 4)) (.s 3 75) (.g 4 39 4))

def tree10_85_18 : Tree :=
  .n 37 (.n 22 (.n 11 (.s 11 11) (.n 15 (.s 15 22) (.n 44 (.s 22 22) (.n 33 (.n 45 (.n 5 (.s 5 40)
  (.n 49 (.n 9 (.s 9 40) (.n 18 (.s 18 22) (.s 3 15) (.n 35 (.s 2 33) (.s 9 35) (.g 18 35 4))) (.g
  4 9 8)) (.s 5 44) (.g 4 49 4)) (.g 5 5 4)) (.s 1 44) (.g 4 45 4)) (.s 11 33) (.g 12 33 4)) (.g 4
  8 4)) (.g 15 38 4)) (.g 11 38 4)) (.n 11 (.n 5 (.s 5 6) (.n 17 (.s 6 11) (.s 5 17) (.g 4 17 8))
  (.g 5 5 4)) (.s 11 11) (.g 11 38 4)) (.n 31 (.s 6 31) (.n 62 (.n 25 (.s 25 37) (.n 56 (.s 6 56)
  (.s 25 31) (.g 4 20 4)) (.g 20 25 4)) (.s 31 31) (.g 8 22 4)) (.g 22 31 4))) (.n 74 (.n 9 (.s 9
  74) (.n 72 (.s 2 72) (.n 76 (.s 2 74) (.n 34 (.s 6 34) (.s 3 34) (.n 43 (.s 40 43) (.s 37 43)
  (.n 10 (.n 79 (.n 5 (.s 5 5) (.n 64 (.s 10 64) (.n 39 (.s 39 40) (.s 37 39) (.n 14 (.n 75 (.n 7
  (.s 7 7) (.n 16 (.s 2 14) (.s 7 9) (.n 65 (.s 10 65) (.s 1 64) (.n 35 (.s 35 40) (.s 35 37) (.n
  18 (.n 71 (.n 56 (.s 18 56) (.n 19 (.n 29 (.s 10 19) (.n 52 (.s 19 52) (.n 30 (.s 10 30) (.s 1
  29) (.n 23 (.n 66 (.n 41 (.s 18 23) (.n 48 (.s 18 48) (.s 7 41) (.g 4 12 4)) (.g 4 41 4)) (.s 29
  37) (.g 4 30 4)) (.s 23 29) (.g 23 30 4))) (.g 4 16 4)) (.g 4 29 4)) (.s 19 37) (.g 19 34 4))
  (.g 4 20 4)) (.s 1 71) (.g 4 35 4)) (.s 9 9) (.g 18 35 4))))) (.g 4 7 4)) (.s 1 75) (.g 4 39 4))
  (.s 5 9) (.g 14 39 4))) (.g 12 20 4)) (.g 5 5 4)) (.s 1 79) (.g 4 43 4)) (.s 1 9) (.g 10 43
  4)))) (.g 4 8 8)) (.g 20 20 4)) (.g 4 9 8)) (.s 37 37) (.g 4 38 4)) (.g 8 37 4)

def tree10_85_19 : Tree :=
  .n 70 (.n 11 (.s 11 70) (.n 15 (.s 15 70) (.n 35 (.s 35 35) (.n 72 (.s 2 70) (.n 76 (.s 6 70)
  (.n 10 (.n 5 (.s 5 5) (.n 60 (.s 10 60) (.n 30 (.s 10 30) (.s 5 30) (.n 45 (.s 40 45) (.s 15 45)
  (.n 71 (.s 6 71) (.s 1 71) (.n 75 (.s 2 75) (.s 1 75) (.n 37 (.s 37 40) (.s 35 37) (.n 14 (.n 73
  (.n 56 (.s 14 56) (.n 21 (.n 19 (.s 2 19) (.n 27 (.s 6 21) (.n 52 (.s 21 52) (.n 26 (.s 14 26)
  (.s 1 26) (.n 25 (.n 62 (.n 39 (.s 14 25) (.n 48 (.s 14 48) (.n 44 (.n 9 (.n 54 (.s 10 44) (.s
  15 39) (.n 18 (.s 9 9) (.s 1 18) (.g 4 18 4))) (.s 9 39) (.g 4 9 4)) (.s 5 39) (.g 4 8 4)) (.g 4
  12 4)) (.g 4 39 4)) (.s 27 35) (.g 4 26 4)) (.s 25 27) (.g 25 26 4))) (.g 8 12 4)) (.g 12 27 4))
  (.g 19 20 4)) (.s 21 35) (.g 21 30 4)) (.g 4 20 4)) (.s 1 72) (.g 4 37 4)) (.s 1 14) (.g 14 37
  4))))))) (.g 8 20 4)) (.g 4 5 4)) (.s 1 10) (.g 10 41 4)) (.g 4 8 8)) (.g 20 20 4)) (.g 12 35
  4)) (.g 4 15 8)) (.g 4 11 8)) (.n 10 (.n 35 (.n 5 (.s 5 5) (.n 71 (.s 6 71) (.s 1 70) (.n 67 (.s
  10 67) (.s 3 67) (.n 22 (.n 11 (.s 11 11) (.n 13 (.s 13 22) (.n 44 (.s 22 22) (.n 31 (.n 18 (.s
  18 22) (.s 5 13) (.n 33 (.s 2 31) (.s 11 33) (.g 18 33 4))) (.s 13 31) (.g 4 31 4)) (.g 4 8 4))
  (.g 13 38 4)) (.g 4 11 8)) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s 2 11) (.s 9 13) (.g 13 38 4)) (.g 9
  38 4)) (.s 11 11) (.g 4 11 8)) (.n 29 (.s 6 29) (.n 58 (.n 19 (.s 19 58) (.n 48 (.s 10 48) (.s
  19 29) (.g 4 12 4)) (.g 19 20 4)) (.s 29 29) (.g 4 22 4)) (.g 22 29 4))))) (.g 4 5 4)) (.s 35
  35) (.g 12 35 4)) (.s 10 70) (.g 10 41 4)) (.n 34 (.s 6 34) (.n 31 (.n 9 (.s 9 31) (.n 10 (.n 18
  (.n 43 (.n 30 (.s 10 30) (.n 13 (.s 13 18) (.n 74 (.s 31 43) (.n 26 (.n 44 (.s 18 26) (.s 30 44)
  (.g 4 8 4)) (.s 13 13) (.g 12 26 4)) (.g 4 38 4)) (.g 13 38 4)) (.g 8 30 4)) (.s 9 34) (.g 4 43
  4)) (.s 9 9) (.g 18 20 4)) (.s 1 9) (.g 10 41 4)) (.g 9 38 4)) (.s 3 31) (.g 20 31 4)) (.g 4 34
  4))

def tree10_85_20 : Tree :=
  .n 38 (.s 2 38) (.n 76 (.n 78 (.s 2 76) (.n 82 (.s 6 76) (.n 44 (.n 46 (.s 2 44) (.s 38 46) (.n
  31 (.n 37 (.s 6 31) (.s 1 37) (.n 77 (.n 75 (.s 2 75) (.s 3 75) (.n 35 (.n 5 (.s 5 35) (.n 79
  (.s 2 77) (.s 1 78) (.n 83 (.s 6 77) (.s 1 82) (.n 9 (.s 9 31) (.n 14 (.n 47 (.n 7 (.s 7 7) (.n
  33 (.s 2 31) (.s 5 33) (.n 18 (.n 29 (.s 2 29) (.s 9 29) (.n 22 (.s 18 22) (.n 65 (.s 18 47) (.n
  11 (.n 56 (.n 13 (.s 2 11) (.s 9 13) (.n 58 (.s 2 56) (.s 7 58) (.g 13 13 4))) (.s 9 56) (.g 4
  20 4)) (.s 11 11) (.g 4 11 8)) (.g 4 29 4)) (.g 22 29 4))) (.s 9 9) (.g 18 33 4))) (.g 7 7 4))
  (.s 9 38) (.g 4 47 4)) (.s 5 9) (.g 14 37 4)) (.g 9 42 4)))) (.g 5 5 4)) (.s 3 35) (.g 8 35 4)))
  (.s 1 77) (.g 8 37 4))) (.n 7 (.n 37 (.s 7 37) (.s 1 37) (.n 77 (.n 47 (.s 7 40) (.s 31 47) (.n
  83 (.s 6 77) (.s 1 82) (.g 4 47 4))) (.s 1 77) (.g 8 37 4))) (.s 7 31) (.g 7 7 4)) (.n 83 (.n 7
  (.s 7 76) (.n 10 (.n 5 (.s 5 5) (.n 85 (.s 2 83) (.s 1 84) (.n 33 (.n 22 (.s 22 22) (.n 11 (.s
  11 33) (.s 11 11) (.g 11 42 4)) (.g 22 31 4)) (.s 5 33) (.g 20 33 4))) (.g 5 5 4)) (.s 3 7) (.g
  4 10 4)) (.g 7 7 4)) (.s 1 82) (.g 20 31 4)))) (.s 38 44) (.g 4 8 4)) (.g 8 42 4)) (.g 4 42 4))
  (.s 38 38) (.g 4 8 8)) (.n 12 (.s 6 6) (.n 72 (.n 74 (.s 2 72) (.n 78 (.s 6 72) (.n 66 (.s 6 66)
  (.s 12 66) (.n 5 (.n 10 (.s 5 5) (.s 10 74) (.n 24 (.n 26 (.s 2 24) (.n 48 (.s 24 24) (.s 26 48)
  (.g 8 8 4)) (.g 8 26 4)) (.s 12 12) (.g 10 24 4))) (.n 17 (.n 11 (.s 6 11) (.s 1 11) (.n 79 (.n
  81 (.s 2 79) (.s 1 80) (.g 11 38 4)) (.s 1 78) (.g 4 11 8))) (.s 5 12) (.g 17 17 4)) (.g 5 5
  4))) (.g 4 42 4)) (.g 4 38 4)) (.s 12 72) (.g 20 20 4)) (.n 83 (.n 77 (.s 6 77) (.s 3 77) (.n 81
  (.s 2 81) (.s 1 80) (.n 85 (.s 2 83) (.s 1 84) tree10_85_18))) (.s 1 83) (.n 41 (.n 39 (.s 2 39)
  (.n 43 (.s 2 41) (.n 82 (.s 41 41) (.s 39 43) (.g 8 42 4)) (.g 8 43 4)) (.g 12 39 4)) (.n 39 (.n
  43 (.n 82 (.s 39 43) (.s 41 41) (.g 8 42 4)) (.s 41 43) (.g 8 43 4)) (.s 39 41) (.g 12 39 4))
  (.n 77 (.n 81 (.n 85 (.n 79 (.s 2 77) (.s 1 79) tree10_85_19) (.s 1 84) (.g 12 41 4)) (.s 1 80)
  (.g 8 41 4)) (.s 3 77) (.g 4 41 4)))))

def tree10_85_21 : Tree :=
  .n 80 (.s 40 40) (.n 42 (.s 2 40) (.n 38 (.s 2 38) (.s 38 42) tree10_85_16) (.n 6 (.n 8 (.s 2 6)
  (.n 72 (.n 78 (.s 6 72) (.n 70 (.s 2 70) (.s 8 70) (.n 7 (.n 3 (.s 3 3) (.n 5 (.s 2 5) (.s 3 5)
  (.g 5 5 4)) (.g 4 42 3)) (.s 1 7) (.g 7 7 7))) (.g 4 42 4)) (.s 8 72) (.g 20 20 4)) (.n 3 (.s 3
  3) (.n 84 (.n 44 (.s 40 44) (.n 78 (.s 6 78) (.n 82 (.s 2 82) (.n 34 (.s 6 34) (.s 34 44) (.n 38
  (.s 2 38) (.s 38 44) tree10_85_17)) (.g 8 42 4)) (.g 4 42 4)) (.g 4 8 4)) tree10_85_20 (.n 12
  (.s 6 6) (.n 9 (.n 7 (.s 2 7) (.n 5 (.n 10 (.s 5 5) (.s 3 7) (.g 10 42 4)) (.s 5 7) (.g 5 5 4))
  (.g 8 20 7)) (.s 3 9) (.g 4 8 9)) (.g 8 12 8))) (.n 38 (.s 2 38) (.n 76 (.n 36 (.s 36 40) (.n 74
  (.s 2 74) (.s 36 38) (.g 8 42 3)) (.g 4 8 3)) (.s 38 38) (.g 4 8 8)) (.g 3 3 4)))) (.n 5 (.n 3
  (.s 2 3) (.s 3 3) (.n 7 (.s 2 5) (.s 1 6) (.g 3 7 4))) (.s 1 5) (.g 5 5 4)) (.g 4 6 4))) (.n 7
  (.n 5 (.s 2 5) (.n 9 (.s 2 7) (.n 8 (.n 14 (.s 7 7) (.s 5 9) (.n 6 (.s 2 6) (.s 1 5) (.n 18 (.n
  16 (.s 2 16) (.n 42 (.s 2 40) (.n 26 (.s 8 18) (.s 16 26) (.g 6 26 6)) (.g 4 6 4)) (.g 16 16 6))
  (.s 9 9) (.g 14 18 6)))) (.s 1 8) (.g 8 8 8)) (.g 4 4 9)) (.g 20 20 5)) (.n 8 (.n 6 (.s 2 6) (.s
  1 6) (.n 16 (.s 8 8) (.n 42 (.s 2 40) (.n 26 (.n 58 (.n 28 (.s 2 26) (.n 56 (.s 2 56) (.s 28 28)
  (.g 4 20 4)) (.g 20 28 4)) (.s 16 42) (.g 6 20 4)) (.s 16 26) (.g 6 26 6)) (.g 4 6 4)) (.g 16 16
  6))) (.s 1 7) (.g 8 8 8)) (.g 4 20 7))

def tree10_85_22 : Tree :=
  .n 32 (.n 16 (.s 16 16) (.n 34 (.s 2 32) (.n 8 (.s 8 32) (.s 8 8) (.n 20 (.s 20 20) (.n 72 (.s
  32 40) (.n 10 (.n 38 (.s 2 38) (.s 34 38) (.n 50 (.s 10 40) (.s 16 34) (.g 4 38 1))) (.s 10 10)
  (.g 1 1 1)) (.g 4 4 8)) (.g 4 8 1))) (.g 1 1 4)) (.g 4 4 1)) (.n 16 (.n 5 (.n 10 (.s 5 5) (.n 20
  (.s 20 20) (.s 10 10) (.n 8 (.s 8 8) (.n 56 (.s 16 40) (.n 48 (.n 42 (.s 2 40) (.s 10 32) (.n 14
  (.s 2 14) (.n 6 (.n 54 (.s 6 48) (.n 18 (.s 2 16) (.s 8 10) (.n 46 (.s 2 46) (.s 8 46) (.g 18 20
  1))) (.g 4 42 1)) (.s 6 8) (.g 6 6 1)) (.g 14 20 1))) (.s 8 48) (.g 20 20 1)) (.g 4 20 4)) (.g 4
  8 1))) (.g 1 1 1)) (.n 10 (.n 37 (.n 27 (.s 10 27) (.s 5 27) (.n 18 (.s 2 16) (.n 39 (.s 2 37)
  (.n 36 (.n 34 (.s 2 34) (.s 5 34) (.g 1 1 4)) (.s 18 18) (.g 1 27 1)) (.g 4 27 1)) (.g 1 18 1)))
  (.s 5 32) (.g 1 4 4)) (.s 5 5) (.g 1 1 1)) (.n 14 (.s 2 14) (.n 18 (.s 2 16) (.s 14 18) (.g 5 5
  1)) (.g 1 5 1))) (.s 16 16) (.g 4 4 1)) (.n 20 (.s 20 20) (.n 10 (.n 12 (.s 2 10) (.n 8 (.s 2 8)
  (.s 8 12) (.n 24 (.n 16 (.s 16 24) (.n 34 (.s 10 24) (.n 48 (.s 24 24) (.n 17 (.n 23 (.s 17 23)
  (.n 3 (.n 64 (.s 24 40) (.s 16 48) (.n 6 (.s 3 3) (.s 6 6) (.g 8 8 6))) (.s 3 20) (.g 4 4 3))
  (.g 1 23 1)) (.s 17 17) (.g 1 8 1)) (.g 8 32 1)) (.g 1 1 4)) (.g 4 4 1)) (.s 12 12) (.g 8 8 1)))
  (.g 12 12 1)) (.s 10 10) (.g 1 1 1)) (.g 4 20 1))

def tree10_85_23 : Tree :=
  .n 38 (.s 38 39) (.s 38 40) (.n 79 (.s 2 77) (.s 1 78) (.n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.n
  6 (.n 9 (.n 75 (.s 2 75) (.s 3 75) (.n 7 (.s 2 5) (.s 3 7) (.n 12 (.s 6 6) (.n 15 (.s 6 9) (.s 3
  12) (.g 4 15 7)) (.g 7 12 7)))) (.s 1 9) (.g 9 38 4)) (.s 3 3) (.g 6 41 4)) (.g 10 37 4)) (.g 3
  3 4)) (.n 6 (.n 10 (.n 73 (.n 3 (.s 3 3) (.n 43 (.n 45 (.s 2 43) (.s 5 40) (.n 81 (.n 83 (.s 2
  81) (.s 5 78) (.n 20 (.s 10 10) (.s 20 20) (.n 8 (.s 2 6) (.s 3 5) (.n 80 (.n 7 (.s 7 73) (.n 74
  (.s 6 74) (.n 47 (.n 75 (.s 2 73) (.s 1 74) (.n 35 (.n 12 (.s 2 10) (.s 5 7) (.n 33 (.s 2 33)
  (.s 7 33) (.n 69 (.n 11 (.s 11 69) (.n 18 (.n 9 (.s 9 9) (.n 31 (.n 13 (.s 13 18) (.n 27 (.n 34
  (.s 34 35) (.s 34 40) (.n 17 (.s 10 17) (.n 22 (.s 22 47) (.s 5 17) (.n 29 (.s 2 27) (.s 11 29)
  (.g 22 29 4))) (.g 17 34 4))) (.s 13 27) (.g 20 27 4)) (.g 13 38 4)) (.s 9 31) (.g 12 31 4)) (.g
  4 9 4)) (.s 7 11) (.g 18 33 4)) (.g 4 11 8)) (.s 5 69) (.g 4 33 4)))) (.s 5 35) (.g 8 35 4)))
  (.s 7 40) (.g 4 47 4)) (.g 4 38 4)) (.g 7 20 7)) (.s 40 40) (.g 8 8 8))))) (.s 3 78) (.g 4 45
  4))) (.s 3 40) (.g 4 43 4)) (.g 3 3 4)) (.s 5 73) (.g 4 37 4)) (.s 5 5) (.g 10 37 4)) (.s 1 5)
  (.g 6 41 4)) (.g 4 5 4)))

def tree10_85_24 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 20 (.s 10 10) (.s 20 20) (.n 13 (.n 23 (.s 10 13) (.n 26 (.s 13 13) (.n
  3 (.s 3 10) (.s 3 23) (.n 14 (.n 27 (.s 13 14) (.s 1 26) (.g 27 27 3)) (.s 14 26) (.g 3 14 3)))
  (.g 20 26 4)) (.g 23 23 4)) (.n 26 (.n 8 (.s 2 8) (.s 5 8) (.n 6 (.n 12 (.s 2 10) (.s 1 12) (.n
  52 (.s 26 26) (.n 45 (.s 6 39) (.s 5 40) (.n 65 (.s 26 39) (.s 13 52) (.n 29 (.s 10 29) (.n 42
  (.n 81 (.s 39 42) (.s 29 52) (.g 4 45 4)) (.s 13 29) (.g 4 42 4)) (.g 4 29 4)))) (.g 8 12 4)))
  (.s 1 5) (.g 6 8 8))) (.s 13 13) (.g 20 26 4)) (.n 49 (.s 10 39) (.n 9 (.n 48 (.s 9 39) (.s 1
  48) (.n 8 (.s 2 8) (.n 3 (.n 42 (.s 3 39) (.n 82 (.n 84 (.s 2 82) (.s 42 42) (.g 4 48 4)) (.s 40
  42) (.g 13 37 4)) (.g 4 42 4)) (.s 3 5) (.g 4 13 3)) (.g 8 8 4))) (.s 9 40) (.g 9 37 4)) (.g 4
  13 4)))) (.g 4 5 4)) (.n 5 (.n 9 (.n 11 (.s 2 9) (.s 1 10) (.n 7 (.s 2 5) (.n 47 (.n 42 (.s 5
  42) (.n 35 (.n 30 (.s 5 30) (.s 10 30) (.n 3 (.s 2 3) (.s 3 7) (.g 3 3 3))) (.s 7 35) (.g 11 35
  4)) (.g 4 42 4)) (.s 7 40) (.g 4 11 4)) (.g 11 11 7))) (.s 1 9) (.g 9 37 4)) (.s 5 5) (.g 4 5
  4)) (.n 6 (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.n 5 (.n 9 (.n 7 (.s 2 5) (.s 1 7) (.n 11 (.s 2 9) (.s
  3 8) (.g 11 11 7))) (.s 1 8) (.g 9 37 4)) (.s 3 5) (.g 4 5 4)) (.g 4 10 8)) (.g 3 10 3)) (.n 3
  (.n 5 (.s 2 3) (.s 1 5) (.g 4 5 4)) (.s 3 3) (.g 3 10 3)) (.n 20 (.n 9 (.n 48 (.s 9 39) (.n 8
  (.n 24 (.n 15 (.s 9 15) (.n 26 (.s 2 24) (.n 52 (.n 60 (.s 8 52) (.n 75 (.n 23 (.s 23 52) (.n 83
  (.s 8 75) (.s 23 60) (.g 10 41 4)) (.g 23 23 4)) (.s 15 60) (.g 6 37 4)) (.g 6 6 6)) (.s 26 26)
  (.g 10 10 4)) (.g 4 26 6)) (.g 15 15 6)) (.s 24 24) (.g 6 24 6)) (.s 8 40) (.g 4 10 8)) (.g 6 10
  4)) (.n 8 (.n 18 (.s 2 18) (.s 9 9) (.n 12 (.s 8 12) (.n 28 (.s 8 20) (.s 12 28) (.g 18 28 4))
  (.g 12 18 6))) (.s 1 8) (.g 4 10 8)) (.g 9 37 4)) (.s 20 20) (.g 10 20 6)))

def tree10_85_25 : Tree :=
  .n 60 (.n 80 (.s 20 60) (.s 40 40) (.n 30 (.s 30 30) (.n 6 (.n 8 (.s 2 6) (.n 54 (.s 6 54) (.n
  46 (.n 44 (.s 2 44) (.n 52 (.s 6 46) (.s 8 44) (.g 10 10 4)) (.g 4 44 4)) (.s 8 46) (.g 4 10 4))
  (.g 4 18 4)) (.g 8 8 8)) (.n 3 (.n 46 (.n 44 (.s 2 44) (.n 38 (.n 8 (.s 8 38) (.n 5 (.s 2 3) (.s
  1 5) (.n 22 (.s 2 20) (.s 8 22) (.g 18 22 5))) (.g 8 8 8)) (.s 6 38) (.g 10 38 4)) (.g 4 44 4))
  (.s 6 40) (.g 4 10 4)) (.s 3 3) (.g 3 4 4)) (.n 22 (.s 2 20) (.n 62 (.s 2 60) (.s 22 40) (.g 4
  10 6)) (.g 10 22 6))) (.g 18 30 4))) (.n 8 (.n 76 (.n 68 (.s 8 68) (.n 28 (.s 8 20) (.s 28 40)
  (.n 78 (.s 2 76) (.n 38 (.s 38 38) (.s 38 40) (.n 74 (.s 2 74) (.n 75 (.n 6 (.s 2 6) (.s 6 68)
  (.n 77 (.s 2 75) (.s 1 77) (.g 6 39 4))) (.s 1 74) (.g 4 39 4)) (.g 4 38 4))) (.g 18 28 4))) (.g
  18 18 4)) (.n 75 (.n 77 (.s 2 75) (.s 1 76) (.n 6 (.s 2 6) (.n 46 (.n 54 (.s 8 46) (.s 6 54) (.g
  4 18 4)) (.s 6 40) (.g 4 10 4)) (.g 6 39 4))) (.s 1 75) (.g 4 39 4)) (.n 6 (.s 2 6) (.n 3 (.n 5
  (.s 2 3) (.s 1 5) (.g 5 39 4)) (.s 3 3) (.g 3 4 4)) (.g 10 18 6))) (.n 52 (.n 54 (.s 2 52) (.n
  46 (.n 48 (.s 2 46) (.s 8 40) (.n 6 (.s 6 46) (.s 6 54) (.g 6 10 4))) (.s 8 46) (.g 4 10 4)) (.g
  4 18 4)) (.s 8 52) (.g 10 10 4)) (.n 80 (.n 78 (.s 2 78) (.n 82 (.s 2 80) (.n 79 (.n 81 (.s 2
  79) (.s 1 81) (.g 10 39 4)) (.s 1 78) (.g 8 39 4)) (.g 8 10 8)) (.g 4 10 8)) (.s 40 40) (.g 8 8
  8))) (.g 10 18 4)

def tree10_85_26 : Tree :=
  .n 18 (.s 2 18) (.n 22 (.s 2 20) (.s 18 22) (.n 58 (.n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 52
  (.s 6 52) (.s 12 40) (.n 10 (.s 10 10) (.n 8 (.s 2 6) (.s 8 10) (.n 5 (.n 80 (.n 75 (.s 5 75)
  (.n 76 (.n 7 (.s 2 5) (.s 3 7) (.n 78 (.s 2 76) (.s 3 75) (.g 7 39 4))) (.s 1 75) (.g 22 22 4))
  (.g 4 39 4)) (.s 40 40) (.g 8 8 8)) (.s 5 5) (.g 4 8 5))) (.g 10 10 4))) (.n 56 (.s 2 56) (.n 38
  (.s 20 38) (.s 18 38) (.n 74 (.n 76 (.s 2 74) (.n 75 (.n 37 (.s 37 37) (.s 3 37) (.n 73 (.s 2
  73) (.s 3 73) (.g 4 37 4))) (.s 1 75) (.g 4 39 4)) (.g 22 22 4)) (.s 18 56) (.g 4 38 4))) (.g 12
  12 4))) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3) (.s 1 5) (.n 41 (.n 17 (.s 3 17) (.s 1 17) (.n 61 (.s 3
  58) (.n 62 (.n 67 (.n 42 (.s 20 42) (.n 59 (.s 3 59) (.n 21 (.s 20 21) (.s 21 21) (.n 65 (.s 2
  65) (.s 6 59) (.g 4 21 5))) (.g 5 22 4)) (.g 5 5 4)) (.s 6 61) (.g 5 22 5)) (.s 1 61) (.g 5 17
  5)) (.g 4 17 5))) (.s 1 40) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 56 (.s 2 56) (.n 74 (.n 76 (.s
  2 74) (.n 75 (.n 77 (.s 2 75) (.s 1 76) (.g 6 39 4)) (.s 1 75) (.g 4 39 4)) (.g 22 22 4)) (.s 18
  56) (.g 4 22 6)) (.g 4 4 6))) (.s 18 40) (.g 4 22 4))) (.n 10 (.s 10 10) (.n 5 (.n 3 (.s 2 3)
  (.n 7 (.s 2 5) (.s 3 7) (.n 43 (.n 41 (.s 2 41) (.s 1 40) (.n 80 (.n 75 (.s 5 75) (.n 78 (.s 2
  78) (.s 3 75) (.g 7 39 4)) (.g 4 39 4)) (.s 40 40) (.g 7 41 4))) (.s 3 40) (.g 4 7 4))) (.g 3 4
  4)) (.s 5 5) (.n 41 (.n 50 (.n 9 (.s 9 41) (.s 1 9) (.n 80 (.n 82 (.s 2 80) (.n 42 (.n 83 (.s 41
  42) (.s 1 82) (.g 4 39 5)) (.s 40 42) (.g 5 5 4)) (.g 5 5 9)) (.s 40 40) (.g 9 39 4))) (.s 10
  40) (.g 5 5 5)) (.s 1 40) (.g 4 5 4))) tree10_85_25)

def tree10_85_27 : Tree :=
  .n 78 (.s 2 78) (.n 75 (.n 77 (.s 2 75) (.s 1 77) (.n 41 (.n 81 (.s 6 75) (.s 3 78) (.n 43 (.s 2
  41) (.s 3 40) (.n 79 (.n 38 (.s 38 41) (.s 38 40) (.n 74 (.s 6 74) (.n 34 (.s 34 41) (.s 34 40)
  (.n 73 (.s 2 73) (.s 1 73) (.n 37 (.n 5 (.s 5 75) (.n 10 (.n 45 (.n 70 (.s 10 70) (.n 8 (.s 2 6)
  (.s 3 5) (.n 83 (.n 35 (.s 2 35) (.s 5 35) (.n 71 (.n 9 (.s 9 71) (.n 14 (.n 7 (.s 7 7) (.n 33
  (.n 69 (.s 2 69) (.s 1 69) (.n 30 (.s 30 41) (.s 30 40) (.n 19 (.s 14 19) (.n 66 (.s 14 66) (.n
  82 (.s 2 80) (.n 21 (.n 11 (.s 10 11) (.n 29 (.n 31 (.s 2 29) (.s 9 31) (.n 67 (.n 85 (.s 2 83)
  (.s 3 82) (.n 22 (.s 22 45) (.s 3 19) (.g 22 31 4))) (.s 1 66) (.g 4 31 4))) (.s 11 29) (.g 8 29
  4)) (.g 11 30 4)) (.s 19 21) (.g 20 21 4)) (.g 20 30 4)) (.g 4 30 4)) (.g 19 30 4)))) (.s 7 33)
  (.g 8 33 4)) (.g 4 7 4)) (.s 5 9) (.g 14 35 4)) (.g 4 9 8)) (.s 1 70) (.g 4 35 4))) (.s 5 78)
  (.g 8 43 4))) (.g 4 34 4)) (.s 5 40) (.g 4 45 4)) (.s 5 5) (.g 10 39 4)) (.n 71 (.n 8 (.s 2 6)
  (.n 9 (.s 9 71) (.s 1 8) (.g 4 5 9)) (.g 4 5 8)) (.s 3 71) (.g 5 34 4))) (.s 3 37) (.g 4 37
  4)))) (.g 4 38 4))) (.s 1 78) (.g 4 43 4)))) (.s 1 40) (.g 4 41 4))) (.s 3 75) (.g 4 39 4)) (.n
  48 (.n 42 (.s 6 42) (.n 82 (.s 2 80) (.s 40 42) (.n 46 (.s 2 46) (.n 23 (.n 25 (.s 2 23) (.n 26
  (.n 21 (.s 2 21) (.s 21 21) (.n 29 (.s 6 23) (.n 57 (.s 23 57) (.n 30 (.n 56 (.s 26 30) (.s 1
  56) (.g 4 20 4)) (.s 1 29) (.g 20 30 4)) (.g 4 21 4)) (.g 21 29 4))) (.s 1 25) (.g 20 26 4)) (.g
  25 25 4)) (.s 23 23) (.g 23 23 4)) (.g 4 46 4))) (.g 4 42 4)) (.n 8 (.s 2 6) (.s 8 40) (.n 21
  (.n 23 (.s 2 21) (.n 42 (.s 21 21) (.n 26 (.n 19 (.s 2 19) (.s 19 23) (.n 5 (.s 5 21) (.n 59 (.s
  21 59) (.n 10 (.n 82 (.s 2 80) (.s 23 59) (.n 11 (.s 10 11) (.s 11 48) (.g 11 39 4))) (.s 5 5)
  (.g 4 10 8)) (.g 8 19 4)) (.g 19 19 5))) (.s 3 23) (.g 20 26 4)) (.g 4 42 4)) (.g 23 23 4)) (.n
  42 (.n 38 (.s 38 42) (.n 44 (.s 2 42) (.n 23 (.n 82 (.s 2 80) (.s 38 44) (.n 25 (.s 2 23) (.n 46
  (.s 23 23) (.s 21 25) (.g 4 46 4)) (.g 25 25 4))) (.s 21 23) (.g 23 23 4)) (.g 4 8 4)) (.g 8 38
  4)) (.s 21 21) (.g 4 42 4)) (.n 74 (.s 6 74) (.n 73 (.n 75 (.s 2 73) (.s 1 74) (.g 4 39 4)) (.s
  1 73) (.g 20 21 4)) (.g 21 21 4)))) (.n 8 (.s 2 6) (.n 5 (.n 7 (.s 2 5) (.s 1 7) (.g 7 39 4))
  (.s 3 5) (.g 4 4 5)) (.g 8 8 4)))

def tree10_85_28 : Tree :=
  .n 39 (.n 41 (.s 2 39) (.s 1 40) (.n 37 (.s 2 37) (.n 77 (.n 38 (.s 38 39) (.s 1 37) (.n 3 (.n
  74 (.s 3 74) (.s 37 37) (.g 4 38 4)) (.s 3 37) (.g 3 3 4))) (.s 37 40) (.g 4 41 4)) (.n 78 (.s
  39 39) (.n 77 tree10_85_23 (.s 1 77) (.g 4 41 4)) tree10_85_24))) (.s 1 39) (.n 20 tree10_85_26
  (.s 20 20) (.n 6 (.n 3 (.s 3 3) (.n 80 tree10_85_27 (.s 40 40) (.n 8 (.s 2 6) (.n 5 (.n 7 (.s 2
  5) (.s 1 7) (.g 4 20 7)) (.s 3 5) (.g 20 20 5)) (.g 8 8 8))) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3)
  (.s 1 5) (.n 41 (.n 80 (.n 83 (.s 3 80) (.n 84 (.n 42 (.s 42 42) (.n 48 (.n 43 (.s 2 41) (.s 1
  42) (.n 7 (.s 7 41) (.s 1 6) (.g 4 7 4))) (.s 6 42) (.g 4 4 5)) (.g 5 5 4)) (.s 1 83) (.g 5 39
  5)) (.g 4 39 5)) (.s 40 40) (.g 20 20 5)) (.s 1 40) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 74 (.n
  72 (.s 2 72) (.n 3 (.n 77 (.s 3 74) (.n 5 (.s 2 3) (.s 5 72) (.n 76 (.s 2 74) (.s 1 76) (.g 5 39
  4))) (.g 6 39 4)) (.n 75 (.n 37 (.s 37 37) (.s 3 37) (.n 73 (.s 2 73) (.s 1 72) (.g 4 37 4)))
  (.s 3 72) (.g 4 39 4)) (.g 3 4 4)) (.g 20 20 4)) (.n 75 (.n 77 (.s 2 75) (.n 3 (.n 72 (.s 3 72)
  (.n 73 (.s 2 73) (.s 1 72) (.n 5 (.s 2 3) (.s 5 72) (.g 5 20 6))) (.g 20 20 4)) (.s 3 74) (.g 3
  4 4)) (.g 6 39 4)) (.s 1 74) (.g 4 39 4)) (.g 6 20 6))))

def tree10_85_29 : Tree :=
  .n 8 (.n 10 (.s 2 8) (.n 16 (.s 8 8) (.n 6 (.s 2 6) (.s 6 10) (.n 20 (.n 56 (.n 18 (.s 2 18) (.n
  58 (.s 2 56) (.s 18 40) (.g 4 6 6)) (.g 4 6 1)) (.s 16 40) (.g 4 4 6)) (.s 10 10) (.g 6 6 1)))
  (.g 4 4 1)) (.g 1 1 1)) (.n 16 (.n 32 (.s 16 16) (.s 8 32) (.n 20 (.n 10 (.s 10 10) (.n 18 (.s 2
  16) (.s 8 10) (.n 5 (.n 30 (.n 3 (.s 2 3) (.n 6 (.n 13 (.n 37 (.n 12 (.s 6 6) (.n 50 (.s 13 37)
  (.s 10 40) (.n 24 (.s 6 24) (.s 12 12) (.g 18 24 1))) (.g 12 12 1)) (.s 3 37) (.g 1 4 4)) (.s 3
  10) (.g 1 4 1)) (.s 3 3) (.g 4 6 1)) (.g 4 4 3)) (.s 10 30) (.g 4 18 1)) (.s 5 5) (.g 5 5 1)))
  (.g 1 1 1)) (.s 20 20) (.g 4 20 1))) (.s 8 8) (.g 4 4 1)) (.n 20 (.n 80 (.n 10 (.s 10 10) (.n 3
  (.n 17 (.s 3 17) (.n 34 (.n 37 (.s 3 34) (.n 5 (.s 2 3) (.s 5 5) (.n 77 (.s 3 77) (.s 37 40) (.g
  5 8 8))) (.g 1 4 4)) (.s 17 17) (.g 1 1 4)) (.g 1 8 1)) (.n 13 (.n 37 (.n 17 (.s 17 20) (.n 24
  (.s 13 24) (.n 41 (.n 7 (.s 7 13) (.s 3 7) (.n 43 (.s 2 41) (.s 3 40) (.g 4 7 4))) (.s 17 24)
  (.g 1 8 4)) (.g 8 8 1)) (.g 1 8 1)) (.s 3 37) (.g 1 4 4)) (.s 3 10) (.g 1 4 1)) (.n 30 (.n 28
  (.s 2 28) (.n 12 (.n 14 (.s 2 12) (.s 14 14) (.g 3 3 1)) (.s 12 28) (.g 1 3 1)) (.g 1 3 3)) (.s
  10 30) (.g 3 3 3))) (.g 1 1 1)) (.s 40 40) (.g 8 8 8)) (.s 20 20) (.g 4 8 1))

def tree10_85_30 : Tree :=
  .n 58 (.n 3 (.s 1 3) (.n 5 (.s 1 4) (.s 2 3) (.n 59 (.s 1 58) (.n 51 (.n 50 (.s 1 50) (.n 52 (.s
  1 51) (.s 2 50) (.g 6 6 5)) (.g 5 5 5)) (.s 8 51) (.g 5 6 5)) (.g 5 6 6))) (.n 54 (.s 4 54) (.n
  57 (.s 1 57) (.n 62 (.s 4 58) (.s 8 54) (.n 11 (.s 1 10) (.n 19 (.n 9 (.s 1 9) (.s 2 9) (.n 39
  (.s 19 39) (.n 68 (.s 10 58) (.s 11 57) (.n 22 (.n 41 (.s 19 22) (.s 2 39) (.g 3 41 3)) (.s 11
  11) (.g 22 22 3))) (.g 6 9 3))) (.s 8 11) (.g 19 19 3)) (.g 3 11 6))) (.g 3 6 6)) (.g 3 3 6)))
  (.n 60 (.n 50 (.s 10 50) (.s 8 50) (.n 5 (.s 1 4) (.n 56 (.s 4 56) (.s 2 56) (.n 3 (.s 1 3) (.s
  2 3) (.n 13 (.n 16 (.n 29 (.s 13 16) (.s 29 29) (.g 3 29 3)) (.s 8 8) (.g 16 16 3)) (.s 5 8) (.g
  13 13 3)))) (.g 5 5 5))) (.s 2 58) (.g 6 6 6)) (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n
  17 (.s 7 10) (.n 9 (.s 1 9) (.s 8 9) (.n 25 (.n 15 (.s 10 15) (.s 2 15) (.n 19 (.n 12 (.s 7 12)
  (.s 5 12) (.n 22 (.n 14 (.s 4 10) (.n 31 (.n 30 (.s 1 30) (.n 60 (.n 85 (.s 25 60) (.n 32 (.s 1
  31) (.s 2 30) (.n 68 (.n 59 (.s 1 59) (.n 62 (.s 31 31) (.n 69 (.s 1 68) (.n 48 (.n 39 (.n 38
  (.s 1 38) (.s 8 30) (.n 47 (.s 1 47) (.s 17 30) (.n 20 (.s 1 19) (.n 65 (.n 66 (.s 1 65) (.n 33
  (.n 34 (.s 1 33) (.s 14 20) (.n 61 (.s 1 60) (.s 2 59) (.g 3 34 3))) (.s 33 33) (.g 3 6 3)) (.g
  3 15 6)) (.s 20 65) (.g 3 38 3)) (.g 3 20 3)))) (.s 30 39) (.g 3 12 3)) (.s 14 48) (.g 9 15 3))
  (.g 6 15 6)) (.g 6 32 3)) (.g 3 32 3)) (.s 17 68) (.g 12 32 3))) (.g 3 58 3)) (.s 30 30) (.g 3 9
  6)) (.g 3 3 3)) (.s 14 17) (.g 3 31 3)) (.n 41 (.s 19 22) (.n 50 (.s 25 25) (.n 33 (.n 52 (.s 19
  33) (.s 2 50) (.g 14 14 3)) (.s 8 33) (.g 3 6 3)) (.g 12 14 3)) (.g 3 14 3))) (.s 5 17) (.g 12
  22 3))) (.s 2 17) (.g 15 19 3))) (.s 8 17) (.g 9 25 3))) (.g 17 17 3)) (.s 2 5) (.g 3 7 6))) (.g
  5 5 6))

def tree10_85_31 : Tree :=
  .n 36 (.n 37 (.s 1 36) (.n 32 (.s 4 32) (.s 5 32) (.n 35 (.s 1 35) (.s 2 35) (.n 7 (.n 6 (.s 1
  6) (.s 2 6) (.n 29 (.s 7 29) (.s 8 29) (.n 80 (.n 44 (.s 36 44) (.n 81 (.s 1 80) (.s 37 44) (.n
  22 (.n 23 (.s 1 22) (.n 60 (.n 61 (.s 1 60) (.n 56 (.s 4 56) (.s 5 56) (.g 3 29 3)) (.g 3 10 6))
  (.s 23 37) (.g 6 6 6)) (.g 10 23 6)) (.s 22 22) (.g 22 35 3))) (.g 10 10 3)) (.s 40 40) (.g 3 29
  6)))) (.s 2 5) (.n 38 (.n 76 (.s 38 38) (.n 39 (.s 1 38) (.s 2 37) (.n 74 (.s 36 38) (.s 2 74)
  (.n 18 (.s 18 18) (.n 19 (.s 19 19) (.s 18 19) (.n 6 (.n 12 (.s 6 6) (.n 30 (.s 6 30) (.s 12 18)
  (.g 3 3 3)) (.g 3 12 3)) (.s 2 6) (.g 7 19 6))) (.g 18 32 3)))) (.g 10 10 7)) (.s 2 38) (.g 7 7
  3))))) (.g 3 10 3)) (.n 44 (.n 45 (.s 1 44) (.s 5 40) (.n 18 (.n 72 (.n 48 (.s 4 44) (.s 8 40)
  (.n 14 (.s 4 14) (.n 12 (.n 30 (.s 12 18) (.n 28 (.s 28 44) (.s 2 28) (.n 62 (.s 18 44) (.n 76
  (.s 4 72) (.s 14 62) (.n 26 (.s 18 26) (.s 14 26) (.g 26 26 3))) (.g 10 28 3))) (.g 3 3 3)) (.s
  2 12) (.g 12 12 3)) (.g 10 14 3))) (.s 36 36) (.g 3 45 3)) (.s 18 18) (.g 3 18 3))) (.s 8 36)
  (.g 10 10 3)) (.n 6 (.n 7 (.s 1 6) (.s 2 5) (.n 38 (.n 34 (.s 4 34) (.n 37 (.s 1 37) (.n 44 (.s
  6 38) (.n 32 (.s 6 32) (.s 2 32) (.n 42 (.s 4 38) (.s 2 40) (.n 39 (.s 1 38) (.s 2 37) (.n 12
  (.s 6 6) (.n 9 (.n 15 (.s 6 9) (.n 30 (.n 59 (.n 13 (.s 4 9) (.s 2 13) (.n 50 (.s 9 50) (.n 62
  (.n 29 (.s 1 29) (.s 5 29) (.n 56 (.s 6 56) (.s 12 44) (.g 3 29 3))) (.s 12 50) (.g 3 3 7)) (.g
  13 13 3))) (.s 15 44) (.g 3 32 3)) (.s 15 15) (.g 3 3 3)) (.g 3 15 3)) (.n 11 (.n 15 (.s 4 11)
  (.n 59 (.n 17 (.s 6 11) (.s 2 15) (.n 48 (.s 11 48) (.s 8 40) (.g 7 17 3))) (.s 15 44) (.g 3 32
  3)) (.g 3 15 3)) (.s 2 9) (.g 7 11 3)) (.g 3 9 3)) (.g 3 12 3))))) (.g 10 10 3)) (.g 3 10 3))
  (.g 3 7 3)) (.s 2 38) (.g 7 7 3))) (.s 2 6) (.g 6 6 3))

def tree10_85_32 : Tree :=
  .n 3 (.s 1 3) (.s 2 3) (.n 40 (.n 44 (.s 4 40) (.n 36 (.s 4 36) (.s 8 36) (.n 6 (.n 39 (.s 1 39)
  (.s 5 39) (.n 7 (.s 1 6) (.s 2 5) (.n 34 (.s 6 34) (.n 46 (.s 6 40) (.s 2 44) (.n 9 (.n 15 (.s 6
  9) (.n 19 (.n 30 (.n 38 (.s 19 19) (.n 11 (.s 11 19) (.n 70 (.s 30 40) (.n 76 (.n 62 (.n 77 (.s
  1 76) (.n 66 (.s 4 62) (.s 11 66) (.g 3 39 3)) (.g 7 46 3)) (.s 8 62) (.g 3 3 7)) (.s 38 38) (.g
  10 10 7)) (.g 7 39 3)) (.g 11 11 3)) (.g 7 7 3)) (.s 15 15) (.g 3 3 3)) (.s 15 19) (.g 3 19 3))
  (.g 7 15 3)) (.n 11 (.n 15 (.s 4 11) (.n 19 (.n 30 (.s 11 19) (.s 15 15) (.g 3 3 3)) (.s 15 19)
  (.g 3 19 3)) (.g 7 15 3)) (.s 2 9) (.g 11 11 3)) (.g 3 9 3))) (.g 3 7 3)))) (.s 2 6) (.g 6 6
  3))) (.g 10 10 3)) tree10_85_31 (.n 6 (.n 13 (.n 7 (.s 1 6) (.s 2 5) (.n 9 (.s 4 9) (.n 14 (.s 1
  13) (.s 5 9) (.n 17 (.s 4 13) (.s 8 9) (.n 30 (.n 34 (.s 4 30) (.n 26 (.s 4 26) (.s 8 26) (.n 60
  (.s 30 30) (.n 51 (.n 52 (.s 1 51) (.s 8 52) (.g 14 14 3)) (.s 9 51) (.g 10 17 3)) (.g 10 26
  3))) (.g 3 7 3)) (.n 38 (.n 76 (.s 38 38) (.n 67 (.n 71 (.s 4 67) (.s 5 71) (.g 7 40 3)) (.s 9
  67) (.g 3 40 3)) (.g 3 17 7)) (.s 8 30) (.g 7 7 3)) (.g 3 3 3)))) (.g 7 9 3))) (.s 5 8) (.g 3 13
  3)) (.s 2 6) (.g 6 10 3)))

def tree10_85_33 : Tree :=
  .n 65 (.n 70 (.n 71 (.s 1 70) (.s 3 68) (.n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9) (.n 21 (.n 26 (.n
  55 (.n 77 (.n 31 (.n 50 (.n 82 (.n 20 (.s 1 20) (.s 2 18) (.n 75 (.n 81 (.s 1 81) (.s 13 68) (.n
  36 (.n 25 (.s 1 25) (.s 7 18) (.n 34 (.s 16 34) (.s 34 34) (.n 79 (.s 4 75) (.n 84 (.s 9 75) (.n
  57 (.s 21 36) (.s 7 57) (.n 12 (.s 1 11) (.n 80 (.n 62 (.s 26 36) (.s 2 62) (.n 17 (.s 1 16) (.n
  85 (.n 14 (.s 14 36) (.s 2 12) (.n 22 (.s 1 21) (.n 27 (.s 1 26) (.n 59 (.s 1 59) (.n 69 (.s 1
  69) (.n 74 (.s 1 74) (.n 19 (.s 19 31) (.s 2 17) (.n 73 (.s 4 73) (.n 78 (.s 1 77) (.n 24 (.s 24
  26) (.s 2 22) (.n 83 (.s 1 82) .k (.g 19 24 5))) (.g 19 19 5)) (.g 14 19 5))) (.g 14 20 5)) (.g
  14 15 5)) (.g 5 14 5)) (.g 14 27 5)) (.g 14 22 5))) (.s 17 68) (.g 20 25 5)) (.g 5 17 5))) (.s
  12 68) (.g 15 25 5)) (.g 5 12 5))) (.g 10 34 5)) (.g 5 34 5)))) (.s 18 18) (.g 5 36 5))) (.s 7
  68) (.g 15 20 5))) (.s 18 64) (.g 10 32 5)) (.s 18 50) (.g 5 5 5)) (.s 13 18) (.g 5 31 5)) (.s
  13 64) (.g 5 32 5)) (.s 13 55) (.g 5 10 5)) (.s 8 18) (.g 5 26 5)) (.s 3 18) (.g 5 21 5)) (.g 18
  18 5)) (.g 13 13 5)) (.s 2 7) (.n 17 (.s 1 16) (.n 81 (.s 11 70) (.s 17 64) (.g 9 32 5)) (.g 9
  17 5)))) (.s 2 68) (.g 15 15 5)) (.s 3 65) (.g 10 15 5)

def tree10_85_34 : Tree :=
  .n 14 (.n 18 (.s 4 14) (.n 15 (.s 1 14) (.s 7 8) (.n 13 (.s 1 13) (.n 72 (.n 36 (.s 36 36) (.s
  18 18) (.n 66 (.s 6 66) (.s 2 64) (.n 11 (.n 16 (.n 71 (.s 1 71) (.s 7 64) (.n 26 (.n 25 (.s 1
  25) (.s 7 18) (.n 3 (.s 1 3) (.n 32 (.s 6 26) (.s 32 32) (.n 77 (.n 82 (.n 81 (.s 1 81) (.n 17
  (.s 1 16) (.s 17 64) (.n 62 (.n 74 (.n 75 (.s 1 74) (.n 73 (.s 1 72) (.s 2 73) (.n 28 (.s 14 14)
  (.n 83 (.s 1 82) (.s 2 81) (.n 31 (.s 31 31) (.s 3 28) (.n 12 (.s 1 11) (.n 76 (.s 1 76) (.s 12
  64) (.g 5 31 5)) (.g 12 31 5)))) (.g 5 28 5))) (.g 10 25 5)) (.s 7 74) (.g 17 17 5)) (.s 2 62)
  (.g 5 17 5))) (.g 5 36 5)) (.s 18 64) (.g 10 32 5)) (.s 13 64) (.g 5 32 5))) (.g 3 25 5))) (.s 8
  18) (.g 5 26 5))) (.s 2 16) (.g 10 16 5)) (.s 2 11) (.g 11 15 5)))) (.s 8 64) (.n 16 (.n 17 (.s
  1 16) (.n 32 (.s 16 16) (.s 32 32) (.n 77 (.n 82 (.n 71 (.s 6 71) (.s 7 64) (.n 26 (.n 27 (.s 1
  26) (.n 81 (.s 1 81) (.s 17 64) (.n 9 (.n 36 (.n 23 (.s 9 14) (.n 50 (.s 14 36) (.s 23 27) (.g 5
  5 5)) (.g 5 23 5)) (.s 18 18) (.g 5 36 5)) (.s 2 7) (.g 9 32 5))) (.g 5 27 5)) (.s 8 18) (.g 5
  26 5))) (.s 18 64) (.g 10 32 5)) (.s 13 64) (.g 5 32 5))) (.g 15 17 5)) (.s 2 16) (.g 16 16 5)))
  (.g 13 15 5))) (.g 10 18 5)) (.s 7 7) (.g 14 14 5)

def tree10_85_35 : Tree :=
  .n 78 (.n 39 (.s 39 39) (.s 17 22) (.n 84 (.s 1 83) (.n 62 (.s 16 62) (.s 22 62) (.n 11 (.n 27
  (.s 11 16) (.n 82 (.s 1 82) (.s 2 82) (.n 13 (.s 1 13) (.n 21 (.n 37 (.s 16 21) (.n 50 (.n 74
  (.s 4 74) (.s 37 37) (.n 29 (.s 21 29) (.s 2 27) (.g 5 29 5))) (.s 13 37) (.g 5 5 5)) (.g 5 37
  5)) (.s 8 13) (.g 21 21 5)) (.n 29 (.n 58 (.s 29 29) (.n 50 (.n 66 (.s 16 50) (.s 8 58) (.g 13
  13 5)) (.s 8 50) (.g 5 5 5)) (.g 5 13 5)) (.s 2 27) (.g 13 29 5)))) (.g 5 27 5)) (.s 3 8) (.g 11
  11 5))) (.g 5 39 5))) (.n 70 (.n 75 (.n 80 (.n 56 (.s 14 56) (.s 22 56) (.n 11 (.n 27 (.s 11 16)
  (.n 66 (.s 4 66) (.s 12 66) (.n 13 (.s 1 13) (.n 71 (.s 1 70) (.s 7 71) (.n 26 (.n 76 (.s 1 75)
  (.s 2 76) (.n 18 (.s 1 18) (.n 31 (.n 60 (.n 50 (.s 19 31) (.n 81 (.s 1 80) (.s 3 78) (.n 36 (.n
  55 (.s 19 36) (.n 34 (.s 26 34) (.s 7 27) (.n 79 (.s 1 79) (.n 23 (.s 4 19) (.s 23 27) (.n 73
  (.n 32 (.s 1 31) (.s 18 32) (.n 77 (.s 4 73) (.s 2 77) (.g 5 32 5))) (.s 18 55) (.g 10 23 5)))
  (.g 5 34 5))) (.g 5 10 5)) (.s 18 18) (.g 5 36 5))) (.g 5 5 5)) (.s 18 60) (.g 5 15 5)) (.s 13
  18) (.g 5 31 5)) (.g 18 18 5))) (.s 13 13) (.g 5 26 5))) (.g 13 13 5))) (.g 5 27 5)) (.s 3 8)
  (.g 5 11 5))) (.s 2 78) (.g 10 30 5)) (.s 3 75) (.g 5 30 5)) (.s 8 70) (.g 5 25 5)) (.n 13 (.s 1
  13) (.n 23 (.s 4 19) (.n 33 (.s 14 19) (.n 50 (.n 55 (.n 31 (.s 19 31) (.s 2 31) (.n 34 (.s 16
  34) (.s 12 22) (.n 79 (.s 4 79) (.n 76 (.n 60 (.s 16 60) (.n 27 (.n 56 (.s 1 55) (.s 23 33) (.n
  11 (.s 11 16) (.s 2 11) (.g 5 11 5))) (.s 27 33) (.g 5 27 5)) (.g 5 15 5)) (.s 3 76) (.g 5 31
  5)) (.g 5 34 5)))) (.s 22 33) (.g 5 10 5)) (.s 17 33) (.g 5 5 5)) (.g 5 33 5)) (.g 15 23 5)) (.g
  13 25 5))

def tree10_85_36 : Tree :=
  .n 83 (.n 72 (.n 11 (.s 11 72) (.s 3 8) (.n 66 (.s 6 66) (.n 71 (.s 1 71) (.n 58 (.s 14 58) (.s
  8 58) (.n 7 (.s 1 6) (.n 69 (.s 14 69) (.s 2 69) (.n 24 (.n 78 (.s 6 72) (.s 7 71) (.n 33 (.s 9
  24) (.s 33 33) (.g 5 33 5))) (.s 12 12) (.g 5 24 5))) (.g 7 11 5))) (.g 11 20 5)) (.g 11 15 5)))
  (.n 60 (.n 70 (.n 75 (.n 80 (.n 69 (.s 1 69) (.s 3 69) (.n 24 (.n 74 (.s 1 74) (.s 2 72) (.n 84
  (.s 1 83) (.s 12 72) (.n 36 (.s 24 36) (.s 36 36) (.n 81 (.s 1 80) (.n 79 (.s 1 79) (.s 2 79)
  (.n 11 (.n 17 (.s 6 11) (.n 22 (.s 11 11) (.n 39 (.n 50 (.s 11 39) (.s 22 50) (.g 5 5 5)) (.s 17
  22) (.g 5 39 5)) (.g 22 22 5)) (.g 17 17 5)) (.s 3 8) (.n 28 (.s 4 24) (.n 56 (.s 4 56) (.s 28
  28) (.g 5 11 5)) (.g 11 28 5)))) (.g 5 36 5))))) (.s 12 12) (.g 5 24 5))) (.s 8 72) (.g 20 20
  5)) (.s 3 72) (.g 15 20 5)) (.s 2 70) (.g 10 20 5)) (.s 12 60) (.g 5 15 5)) (.n 16 (.n 17 (.s 1
  16) (.n 22 (.s 6 16) (.n 19 (.n 25 (.s 6 19) (.s 3 22) (.n 7 (.s 1 6) (.n 30 (.s 14 16) (.s 8
  22) tree10_85_35) (.g 7 25 5))) (.s 2 17) (.g 5 19 5)) (.g 10 22 5)) (.g 15 17 5)) (.s 8 8) (.g
  16 16 5))) (.n 75 (.n 80 (.n 71 (.s 4 71) (.s 12 71) (.n 16 (.n 7 (.s 1 6) (.n 19 (.n 81 (.s 1
  80) (.s 2 81) (.n 76 (.s 1 75) (.s 7 76) (.n 18 (.s 1 18) (.n 26 (.n 36 (.n 50 (.s 14 36) (.n 55
  (.s 19 36) (.n 32 (.s 4 32) (.s 18 32) (.n 62 (.s 26 36) (.s 7 55) (.n 17 (.s 1 16) (.n 28 (.s 9
  19) (.s 28 55) (.n 73 (.n 13 (.s 1 13) (.n 77 (.s 4 73) (.n 31 (.n 60 (.n 29 (.s 29 31) (.s 12
  17) (.n 74 (.s 1 73) (.s 3 74) (.g 5 29 5))) (.s 17 60) (.g 5 15 5)) (.s 13 18) (.g 5 31 5)) (.g
  5 32 5)) (.g 13 28 5)) (.s 18 55) (.g 5 28 5))) (.g 5 17 5)))) (.g 5 10 5)) (.g 5 5 5)) (.s 18
  18) (.g 5 36 5)) (.s 8 18) (.g 5 26 5)) (.g 18 18 5)))) (.s 7 12) (.g 5 19 5)) (.g 5 10 7)) (.s
  8 8) (.g 15 16 5))) (.s 3 80) (.g 20 20 5)) (.s 8 75) (.g 15 20 5)) (.n 7 (.s 1 6) (.n 23 (.s 9
  14) (.n 28 (.s 14 14) (.n 19 (.n 33 (.s 14 19) (.n 38 (.s 19 19) (.n 50 (.n 25 (.s 6 19) (.s 2
  23) (.n 18 (.s 1 18) (.n 31 (.s 19 31) (.s 2 31) (.n 76 (.n 56 (.s 6 50) (.s 18 38) (.n 11 (.n
  65 (.s 11 65) (.n 26 (.s 26 50) (.s 2 26) (.n 71 (.n 60 (.s 11 60) (.n 67 (.s 4 67) (.s 2 65)
  (.n 22 (.s 11 11) (.s 22 38) (.g 5 22 5))) (.g 5 15 5)) (.s 33 38) (.g 5 26 5))) (.g 5 20 5))
  (.s 3 8) (.g 5 11 5))) (.s 38 38) (.g 5 31 5))) (.g 18 25 5))) (.s 12 38) (.g 5 5 5)) (.g 5 38
  5)) (.g 10 33 5)) (.s 7 12) (.g 5 19 5)) (.g 15 28 5)) (.g 20 23 5)) (.g 7 20 7))

def tree10_85_37 : Tree :=
  .n 64 (.n 60 (.s 4 60) (.n 68 (.s 4 64) (.s 8 60) (.n 6 (.n 7 (.s 1 6) (.n 14 (.n 18 (.s 4 14)
  (.n 50 (.s 14 50) (.n 58 (.s 6 58) (.s 2 58) (.n 9 (.n 13 (.s 1 13) (.n 55 (.s 9 55) (.n 15 (.s
  1 14) (.s 2 13) (.n 3 (.s 1 3) (.n 70 (.s 6 64) (.n 78 (.s 14 64) (.s 8 70) (.n 28 (.s 14 14)
  (.n 32 (.s 32 32) (.s 18 32) (.n 77 (.n 83 (.s 6 77) (.s 13 70) (.n 11 (.n 12 (.s 1 11) (.n 19
  (.n 38 (.s 19 19) (.s 12 38) (.g 5 38 5)) (.s 7 12) (.g 19 19 5)) (.n 26 (.n 31 (.n 57 (.s 26
  31) (.s 2 55) (.g 5 12 5)) (.s 3 28) (.g 12 31 5)) (.s 2 26) (.g 12 26 5))) (.s 2 11) (.g 11 32
  5))) (.s 7 70) (.g 5 32 5))) (.g 10 28 5))) (.g 15 15 5)) (.g 3 15 5))) (.g 5 10 5)) (.g 5 13
  5)) (.s 2 7) (.g 9 9 5))) (.g 5 5 5)) (.g 10 18 5)) (.s 7 7) (.g 14 14 5)) (.g 5 7 7)) (.s 2 6)
  (.g 10 10 6))) (.g 10 10 5)) (.n 68 (.n 72 (.s 4 68) (.s 8 64) (.n 16 (.n 32 (.s 16 16) (.s 32
  32) (.n 3 (.s 1 3) (.n 67 (.s 1 67) (.s 3 64) (.n 17 (.s 1 16) (.n 15 (.s 1 15) (.s 2 15) (.n 12
  (.s 4 12) (.n 34 (.s 34 34) (.s 17 17) (.n 84 (.s 16 68) (.n 82 (.n 52 (.s 16 52) (.s 12 52) (.n
  6 (.n 7 (.s 1 6) (.n 77 (.n 66 (.s 16 66) (.s 2 64) (.n 11 (.n 79 (.s 11 68) (.n 81 (.s 1 81)
  (.s 2 79) (.n 9 (.s 9 68) (.s 2 7) (.g 9 32 5))) (.g 5 34 5)) (.s 3 8) (.g 11 15 5))) (.s 7 77)
  (.g 5 32 5)) (.g 5 7 5)) (.s 2 6) (.g 6 6 5))) (.s 2 82) (.g 10 32 5)) (.g 10 34 5))) (.g 12 15
  5))) (.g 10 17 5))) (.g 3 5 3))) (.s 8 8) (.g 16 16 5))) (.n 60 (.n 56 (.s 4 56) (.s 8 56) (.n 6
  (.n 66 (.s 6 60) (.s 2 64) (.n 16 (.n 7 (.s 1 6) (.n 32 (.s 16 16) (.s 32 32) (.n 3 (.s 1 3) (.n
  11 (.n 76 (.s 16 60) (.s 8 68) (.n 15 (.s 1 15) (.s 7 8) tree10_85_33)) (.s 3 8) (.g 5 11 5))
  (.g 3 5 3))) (.g 5 5 7)) (.s 8 8) (.g 10 16 5))) (.s 2 6) (.g 6 10 5))) (.s 8 60) (.g 10 10 5))
  (.n 6 (.n 7 (.s 1 6) tree10_85_34 (.g 5 7 7)) (.s 2 6) (.g 10 10 6))) (.n 6 (.n 12 (.s 6 6) (.n
  14 (.n 20 (.s 6 14) (.s 8 12) (.n 3 (.s 1 3) (.n 15 (.s 1 14) (.s 3 12) (.n 9 tree10_85_36 (.s 3
  9) (.g 9 15 5))) (.g 20 20 3))) (.s 2 12) (.g 10 14 5)) (.g 12 12 5)) (.s 2 6) (.g 6 10 6))

def tree10_85_38 : Tree :=
  .n 14 (.n 18 (.s 4 14) (.n 28 (.s 14 14) (.n 56 (.n 10 (.s 4 10) (.s 10 18) (.n 26 (.n 60 (.s 4
  56) (.n 82 (.s 26 56) (.n 58 (.n 84 (.s 26 58) (.s 2 82) (.g 10 10 8)) (.s 2 58) (.g 8 10 5))
  (.g 8 10 8)) (.g 10 10 5)) (.s 2 26) (.g 10 26 5))) (.s 28 28) (.g 8 8 5)) (.g 8 28 5)) (.g 18
  18 5)) (.n 7 (.n 28 (.n 6 (.s 1 6) (.n 56 (.s 28 28) (.n 50 (.n 3 (.s 1 3) (.s 3 3) (.n 32 (.s 4
  28) (.n 46 (.s 4 46) (.s 14 32) (.g 3 3 5)) (.g 3 5 3))) (.s 6 50) (.g 5 5 5)) (.g 8 8 5)) (.g 6
  6 8)) (.s 14 14) (.g 8 28 5)) (.s 7 7) (.g 5 7 8)) (.n 51 (.n 50 (.s 1 50) (.n 52 (.s 1 51) (.s
  2 50) (.n 3 (.s 1 3) (.n 6 (.n 53 (.n 59 (.s 6 53) (.n 56 (.n 62 (.s 6 56) (.s 3 59) (.g 8 14
  5)) (.s 3 56) (.g 8 8 5)) (.g 5 14 5)) (.s 3 50) (.g 5 8 5)) (.s 3 3) (.g 6 6 5)) (.g 14 14 3)))
  (.g 5 5 5)) (.n 53 (.n 49 (.s 4 49) (.s 2 49) (.n 3 (.s 1 3) (.n 6 (.n 59 (.s 6 53) (.n 56 (.n
  62 (.s 6 56) (.s 3 59) (.g 8 14 5)) (.s 3 56) (.g 8 8 5)) (.g 5 14 5)) (.s 3 3) (.g 14 14 6))
  (.g 3 49 3))) (.s 2 51) (.g 5 8 5)) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 10 (.s 4 6) (.s 3 7)
  (.n 28 (.n 56 (.s 28 28) (.n 53 (.n 59 (.s 6 53) (.s 3 56) (.g 5 14 5)) (.s 3 53) (.g 5 8 5))
  (.g 8 8 5)) (.n 26 (.n 56 (.n 22 (.s 4 22) (.n 50 (.s 6 50) (.s 22 28) (.g 5 5 5)) (.g 14 22 5))
  (.s 28 28) (.g 8 8 5)) (.s 2 26) (.g 10 26 5)) (.g 8 28 5))) (.g 5 7 8)) (.s 3 3) (.g 5 6 5))
  (.g 3 8 5)))

def tree10_85_39 : Tree :=
  .n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 35 (.n 70 (.s 35 35) (.n 75 (.n 40 (.s 35 40) (.n 30
  (.n 65 (.s 30 35) (.s 5 65) (.n 38 (.n 42 (.s 4 38) (.s 2 40) (.n 10 (.n 15 (.s 15 15) (.n 74
  (.s 1 74) (.n 9 (.s 1 9) (.n 69 (.n 68 (.s 1 68) (.s 2 68) (.n 36 (.s 1 35) (.n 85 (.s 10 75)
  (.s 15 70) (.n 34 (.s 1 34) (.s 2 34) (.n 6 (.s 4 6) (.s 6 9) (.g 3 34 6)))) (.g 8 36 3))) (.s 5
  69) (.g 3 42 3)) (.g 9 9 3)) (.g 8 42 3)) (.g 3 15 3)) (.s 5 5) (.g 8 10 3))) (.s 2 38) (.g 3 38
  3))) (.s 30 40) (.g 3 3 3)) (.g 8 8 3)) (.s 5 70) (.g 3 8 8)) (.g 3 3 8)) (.n 30 (.n 40 (.n 70
  (.s 30 40) (.s 35 35) (.g 3 3 8)) (.s 5 35) (.g 8 8 3)) (.s 5 30) (.g 3 3 3)) (.g 3 8 3))) (.n
  76 (.n 77 (.s 1 76) (.n 80 (.s 4 76) (.n 75 (.s 1 75) (.s 2 75) (.n 3 (.s 1 3) (.s 3 77) (.g 3 8
  8))) (.g 8 8 8)) (.g 5 8 8)) (.n 74 (.n 78 (.s 4 74) (.s 2 76) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1
  6) (.n 80 (.s 6 74) (.n 9 (.n 73 (.s 1 73) (.s 3 73) (.n 10 (.s 1 9) (.s 3 7) (.n 82 (.n 83 (.s
  1 82) (.s 3 80) (.n 14 (.n 23 (.s 9 14) (.n 25 (.n 11 (.s 11 14) (.n 20 (.s 6 14) (.s 3 20) (.n
  13 (.s 1 13) (.s 2 11) (.g 13 20 5))) (.g 8 11 8)) (.s 2 23) (.g 8 25 5)) (.g 10 23 5)) (.s 7 7)
  (.g 5 14 8))) (.s 2 80) (.g 8 10 8)))) (.s 2 7) (.g 5 9 8)) (.g 8 8 8)) (.g 7 7 8)) (.s 3 3) (.g
  6 8 8)) (.n 37 (.s 37 37) (.n 70 (.s 4 70) (.n 33 (.n 34 (.s 1 33) (.n 32 (.s 1 32) (.s 2 32)
  (.g 3 5 3)) (.g 5 5 3)) (.s 33 37) (.g 5 33 5)) (.g 3 3 8)) (.g 5 8 3)))) (.s 2 74) (.g 5 5 8))
  tree10_85_38)

def tree10_85_40 : Tree :=
  .n 12 (.n 24 (.s 12 12) (.n 22 (.n 10 (.s 10 12) (.n 26 (.s 4 22) (.s 2 24) (.n 34 (.s 12 22)
  (.s 10 24) (.n 18 (.s 4 18) (.n 9 (.n 3 (.s 3 9) (.n 13 (.s 4 9) (.s 3 10) (.g 13 13 1)) (.g 1 1
  3)) (.s 9 9) (.g 9 9 1)) (.g 8 18 1)))) (.g 1 1 1)) (.s 2 22) (.n 6 (.s 6 6) (.n 3 (.n 7 (.s 3
  4) (.n 13 (.n 17 (.s 4 13) (.s 7 17) (.g 1 8 1)) (.s 6 7) (.g 1 13 1)) (.g 7 7 1)) (.s 3 3) (.n
  26 (.n 30 (.s 4 26) (.s 6 24) (.g 3 3 3)) (.s 2 24) (.g 1 1 3))) (.g 6 8 1))) (.g 8 8 1)) (.n 10
  (.n 24 (.n 6 (.s 4 6) (.s 6 6) (.n 20 (.s 4 20) (.n 14 (.s 4 10) (.s 2 12) (.n 5 (.s 5 5) (.n 28
  (.s 4 24) (.n 15 (.n 30 (.s 15 15) (.s 2 28) (.g 8 14 1)) (.s 5 15) (.g 1 6 1)) (.g 6 14 1)) (.g
  1 5 1))) (.g 6 6 1))) (.s 12 12) (.g 8 8 1)) (.s 2 10) (.g 1 1 1)) (.n 14 (.n 10 (.s 4 10) (.n
  28 (.s 14 14) (.n 18 (.s 4 14) (.s 10 18) (.n 38 (.n 24 (.s 14 24) (.n 34 (.s 4 34) (.s 10 24)
  (.g 8 18 1)) (.g 8 8 1)) (.s 10 28) (.g 12 18 1))) (.g 8 12 1)) (.g 1 1 1)) (.n 28 (.n 24 (.s 4
  24) (.n 32 (.s 4 28) (.n 10 (.n 18 (.s 10 18) (.s 14 18) (.n 38 (.s 10 28) (.s 14 24) (.g 12 18
  1))) (.s 10 14) (.g 1 1 1)) (.g 12 12 1)) (.g 8 8 1)) (.s 14 14) (.g 8 12 1)) (.n 17 (.n 34 (.s
  17 17) (.n 32 (.n 36 (.s 4 32) (.s 2 34) (.g 14 14 1)) (.s 2 32) (.g 12 12 1)) (.g 12 14 1)) (.n
  34 (.n 30 (.s 4 30) (.n 28 (.n 32 (.s 4 28) (.s 2 30) (.g 12 12 1)) (.s 2 28) (.g 8 12 1)) (.g 8
  14 1)) (.s 17 17) (.g 12 14 1)) (.g 1 8 1)))

def tree10_85_41 : Tree :=
  .n 38 (.s 38 40) (.s 38 39) (.n 79 (.s 1 78) (.s 2 77) (.n 5 (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n
  73 (.s 5 73) (.n 3 (.n 43 (.s 3 40) (.n 45 (.s 5 40) (.s 2 43) (.n 81 (.s 3 78) (.n 83 (.s 5 78)
  (.s 2 81) (.n 20 (.s 20 20) (.s 10 10) (.n 8 (.s 3 5) (.s 2 6) (.n 80 (.s 40 40) (.n 7 (.n 74
  (.n 47 (.s 7 40) (.n 75 (.s 1 74) (.s 2 73) (.n 35 (.s 5 35) (.n 12 (.s 5 7) (.s 2 10) (.n 33
  (.s 7 33) (.s 2 33) (.n 69 (.s 5 69) (.n 11 (.n 18 (.s 7 11) (.n 9 (.n 31 (.s 9 31) (.n 13 (.n
  27 (.s 13 27) (.n 34 (.s 34 40) (.s 34 35) (.n 17 (.n 22 (.s 5 17) (.s 22 47) (.n 29 (.s 11 29)
  (.s 2 27) (.g 22 29 4))) (.s 10 17) (.g 17 34 4))) (.g 20 27 4)) (.s 13 18) (.g 13 38 4)) (.g 12
  31 4)) (.s 9 9) (.g 4 9 4)) (.g 18 33 4)) (.s 11 69) (.g 4 11 8)) (.g 4 33 4)))) (.g 8 35 4)))
  (.g 4 47 4)) (.s 6 74) (.g 4 38 4)) (.s 7 73) (.g 7 20 7)) (.g 8 8 8))))) (.g 4 45 4))) (.g 4 43
  4)) (.s 3 3) (.g 3 3 4)) (.g 4 37 4)) (.g 10 37 4)) (.g 6 41 4)) (.n 3 (.n 10 (.n 6 (.s 3 3) (.n
  9 (.s 1 9) (.n 75 (.s 3 75) (.s 2 75) (.n 7 (.s 3 7) (.s 2 5) (.n 12 (.n 15 (.s 3 12) (.s 6 9)
  (.g 4 15 7)) (.s 6 6) (.g 7 12 7)))) (.g 9 38 4)) (.g 6 41 4)) (.s 5 5) (.g 10 37 4)) (.s 2 3)
  (.g 3 3 4)) (.g 4 5 4)))

def tree10_85_42 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 7 (.n 47 (.s 7 40) (.n 42 (.n
  35 (.s 7 35) (.n 30 (.s 10 30) (.s 5 30) (.n 3 (.s 3 7) (.s 2 3) (.g 3 3 3))) (.g 11 35 4)) (.s
  5 42) (.g 4 42 4)) (.g 4 11 4)) (.s 2 5) (.g 11 11 7))) (.g 9 37 4)) (.g 4 5 4)) (.n 5 (.n 20
  (.s 20 20) (.s 10 10) (.n 13 (.n 26 (.s 13 13) (.n 8 (.s 5 8) (.s 2 8) (.n 6 (.s 1 5) (.n 12 (.s
  1 12) (.s 2 10) (.n 52 (.n 45 (.s 5 40) (.s 6 39) (.n 65 (.s 13 52) (.s 26 39) (.n 29 (.n 42 (.s
  13 29) (.n 81 (.s 29 52) (.s 39 42) (.g 4 45 4)) (.g 4 42 4)) (.s 10 29) (.g 4 29 4)))) (.s 26
  26) (.g 8 12 4))) (.g 6 8 8))) (.g 20 26 4)) (.n 23 (.n 26 (.n 3 (.s 3 23) (.s 3 10) (.n 14 (.s
  14 26) (.n 27 (.s 1 26) (.s 13 14) (.g 27 27 3)) (.g 3 14 3))) (.s 13 13) (.g 20 26 4)) (.s 10
  13) (.g 23 23 4)) (.n 49 (.n 9 (.s 9 40) (.n 48 (.s 1 48) (.s 9 39) (.n 8 (.n 3 (.s 3 5) (.n 42
  (.n 82 (.s 40 42) (.n 84 (.s 42 42) (.s 2 82) (.g 4 48 4)) (.g 13 37 4)) (.s 3 39) (.g 4 42 4))
  (.g 4 13 3)) (.s 2 8) (.g 8 8 4))) (.g 9 37 4)) (.s 10 39) (.g 4 13 4)))) (.s 5 5) (.g 4 5 4))
  (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.g 4 5 4)) (.g 3 10 3)) (.n 3 (.n 8 (.n 5 (.s 3 5)
  (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 5) (.n 11 (.s 3 8) (.s 2 9) (.g 11 11 7))) (.g 9 37 4)) (.g
  4 5 4)) (.s 2 6) (.g 4 10 8)) (.s 3 3) (.g 3 10 3)) (.n 20 (.s 20 20) (.n 9 (.n 8 (.s 1 8) (.n
  18 (.s 9 9) (.s 2 18) (.n 12 (.n 28 (.s 12 28) (.s 8 20) (.g 18 28 4)) (.s 8 12) (.g 12 18 6)))
  (.g 4 10 8)) (.n 48 (.n 8 (.s 8 40) (.n 24 (.s 24 24) (.n 15 (.n 26 (.n 52 (.s 26 26) (.n 60 (.n
  75 (.s 15 60) (.n 23 (.n 83 (.s 23 60) (.s 8 75) (.g 10 41 4)) (.s 23 52) (.g 23 23 4)) (.g 6 37
  4)) (.s 8 52) (.g 6 6 6)) (.g 10 10 4)) (.s 2 24) (.g 4 26 6)) (.s 9 15) (.g 15 15 6)) (.g 6 24
  6)) (.g 4 10 8)) (.s 9 39) (.g 6 10 4)) (.g 9 37 4)) (.g 10 20 6)))

def tree10_85_43 : Tree :=
  .n 60 (.n 8 (.n 52 (.s 8 52) (.n 54 (.n 46 (.s 8 46) (.n 48 (.s 8 40) (.s 2 46) (.n 6 (.s 6 54)
  (.s 6 46) (.g 6 10 4))) (.g 4 10 4)) (.s 2 52) (.g 4 18 4)) (.g 10 10 4)) (.n 76 (.n 75 (.s 1
  75) (.n 77 (.s 1 76) (.s 2 75) (.n 6 (.n 46 (.s 6 40) (.n 54 (.s 6 54) (.s 8 46) (.g 4 18 4))
  (.g 4 10 4)) (.s 2 6) (.g 6 39 4))) (.g 4 39 4)) (.n 68 (.n 28 (.s 28 40) (.s 8 20) (.n 78 (.n
  38 (.s 38 40) (.s 38 38) (.n 74 (.n 75 (.s 1 74) (.n 6 (.s 6 68) (.s 2 6) (.n 77 (.s 1 77) (.s 2
  75) (.g 6 39 4))) (.g 4 39 4)) (.s 2 74) (.g 4 38 4))) (.s 2 76) (.g 18 28 4))) (.s 8 68) (.g 18
  18 4)) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.g 5 39 4)) (.g 3 4 4)) (.s 2 6) (.g 10 18
  6))) (.n 80 (.s 40 40) (.n 78 (.n 82 (.n 79 (.s 1 78) (.n 81 (.s 1 81) (.s 2 79) (.g 10 39 4))
  (.g 8 39 4)) (.s 2 80) (.g 8 10 8)) (.s 2 78) (.g 4 10 8)) (.g 8 8 8))) (.n 80 (.s 40 40) (.s 20
  60) (.n 30 (.n 6 (.n 3 (.s 3 3) (.n 46 (.s 6 40) (.n 44 (.n 38 (.s 6 38) (.n 8 (.n 5 (.s 1 5)
  (.s 2 3) (.n 22 (.s 8 22) (.s 2 20) (.g 18 22 5))) (.s 8 38) (.g 8 8 8)) (.g 10 38 4)) (.s 2 44)
  (.g 4 44 4)) (.g 4 10 4)) (.g 3 4 4)) (.n 8 (.n 54 (.n 46 (.s 8 46) (.n 44 (.n 52 (.s 8 44) (.s
  6 46) (.g 10 10 4)) (.s 2 44) (.g 4 44 4)) (.g 4 10 4)) (.s 6 54) (.g 4 18 4)) (.s 2 6) (.g 8 8
  8)) (.n 22 (.n 62 (.s 22 40) (.s 2 60) (.g 4 10 6)) (.s 2 20) (.g 10 22 6))) (.s 30 30) (.g 18
  30 4))) (.g 10 18 4)

def tree10_85_44 : Tree :=
  .n 18 (.n 22 (.s 18 22) (.s 2 20) (.n 58 (.s 18 40) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3)
  (.n 41 (.s 1 40) (.n 17 (.s 1 17) (.s 3 17) (.n 61 (.n 62 (.s 1 61) (.n 67 (.s 6 61) (.n 42 (.n
  59 (.n 21 (.s 21 21) (.s 20 21) (.n 65 (.s 6 59) (.s 2 65) (.g 4 21 5))) (.s 3 59) (.g 5 22 4))
  (.s 20 42) (.g 5 5 4)) (.g 5 22 5)) (.g 5 17 5)) (.s 3 58) (.g 4 17 5))) (.g 4 5 4))) (.g 3 4
  4)) (.n 3 (.n 12 (.n 52 (.s 12 40) (.s 6 52) (.n 10 (.n 8 (.s 8 10) (.s 2 6) (.n 5 (.s 5 5) (.n
  80 (.s 40 40) (.n 75 (.n 76 (.s 1 75) (.n 7 (.s 3 7) (.s 2 5) (.n 78 (.s 3 75) (.s 2 76) (.g 7
  39 4))) (.g 22 22 4)) (.s 5 75) (.g 4 39 4)) (.g 8 8 8)) (.g 4 8 5))) (.s 10 10) (.g 10 10 4)))
  (.s 6 6) (.n 56 (.n 38 (.s 18 38) (.s 20 38) (.n 74 (.s 18 56) (.n 76 (.n 75 (.s 1 75) (.n 37
  (.s 3 37) (.s 37 37) (.n 73 (.s 3 73) (.s 2 73) (.g 4 37 4))) (.g 4 39 4)) (.s 2 74) (.g 22 22
  4)) (.g 4 38 4))) (.s 2 56) (.g 12 12 4))) (.s 3 3) (.g 3 4 4)) (.n 56 (.n 74 (.s 18 56) (.n 76
  (.n 75 (.s 1 75) (.n 77 (.s 1 76) (.s 2 75) (.g 6 39 4)) (.g 4 39 4)) (.s 2 74) (.g 22 22 4))
  (.g 4 22 6)) (.s 2 56) (.g 4 4 6))) (.g 4 22 4))) (.s 2 18) (.n 10 (.n 5 (.s 5 5) (.n 3 (.n 7
  (.s 3 7) (.s 2 5) (.n 43 (.s 3 40) (.n 41 (.s 1 40) (.s 2 41) (.n 80 (.s 40 40) (.n 75 (.n 78
  (.s 3 75) (.s 2 78) (.g 7 39 4)) (.s 5 75) (.g 4 39 4)) (.g 7 41 4))) (.g 4 7 4))) (.s 2 3) (.g
  3 4 4)) (.n 41 (.s 1 40) (.n 50 (.s 10 40) (.n 9 (.s 1 9) (.s 9 41) (.n 82 (.n 42 (.s 40 42) (.n
  83 (.s 1 82) (.s 41 42) (.g 4 39 5)) (.g 5 5 4)) (.s 41 41) (.g 5 5 9))) (.g 5 5 5)) (.g 4 5
  4))) (.s 10 10) tree10_85_43)

def tree10_85_45 : Tree :=
  .n 78 (.n 75 (.s 3 75) (.n 77 (.s 1 77) (.s 2 75) (.n 41 (.s 1 40) (.n 81 (.s 3 78) (.s 6 75)
  (.n 43 (.s 3 40) (.s 2 41) (.n 79 (.s 1 78) (.n 38 (.s 38 40) (.s 38 41) (.n 74 (.n 34 (.s 34
  40) (.s 34 41) (.n 73 (.s 1 73) (.s 2 73) (.n 37 (.s 3 37) (.n 5 (.n 10 (.s 5 5) (.n 45 (.s 5
  40) (.n 70 (.n 8 (.s 3 5) (.s 2 6) (.n 83 (.s 5 78) (.n 35 (.s 5 35) (.s 2 35) (.n 71 (.s 1 70)
  (.n 9 (.n 14 (.s 5 9) (.n 7 (.n 33 (.s 7 33) (.n 69 (.s 1 69) (.s 2 69) (.n 30 (.s 30 40) (.s 30
  41) (.n 19 (.n 66 (.n 82 (.n 21 (.s 19 21) (.n 11 (.n 29 (.s 11 29) (.n 31 (.s 9 31) (.s 2 29)
  (.n 67 (.s 1 66) (.n 85 (.s 3 82) (.s 2 83) (.n 22 (.s 3 19) (.s 22 45) (.g 22 31 4))) (.g 4 31
  4))) (.g 8 29 4)) (.s 10 11) (.g 11 30 4)) (.g 20 21 4)) (.s 2 80) (.g 20 30 4)) (.s 14 66) (.g
  4 30 4)) (.s 14 19) (.g 19 30 4)))) (.g 8 33 4)) (.s 7 7) (.g 4 7 4)) (.g 14 35 4)) (.s 9 71)
  (.g 4 9 8)) (.g 4 35 4))) (.g 8 43 4))) (.s 10 70) (.g 4 34 4)) (.g 4 45 4)) (.g 10 39 4)) (.s 5
  75) (.n 8 (.n 82 (.s 8 74) (.s 2 80) (.g 4 38 5)) (.s 2 6) (.g 4 5 8))) (.g 4 37 4)))) (.s 6 74)
  (.g 4 38 4))) (.g 4 43 4)))) (.g 4 41 4))) (.g 4 39 4)) (.s 2 78) (.n 48 (.n 8 (.s 8 40) (.s 2
  6) (.n 21 (.n 42 (.s 21 21) (.n 38 (.n 44 (.n 23 (.s 21 23) (.n 82 (.s 38 44) (.s 2 80) (.n 25
  (.n 46 (.s 21 25) (.s 23 23) (.g 4 46 4)) (.s 2 23) (.g 25 25 4))) (.g 23 23 4)) (.s 2 42) (.g 4
  8 4)) (.s 38 42) (.g 8 38 4)) (.g 4 42 4)) (.n 23 (.n 42 (.n 26 (.s 3 23) (.n 19 (.s 19 23) (.s
  2 19) (.n 5 (.n 59 (.n 10 (.s 5 5) (.n 82 (.s 23 59) (.s 2 80) (.n 11 (.s 11 48) (.s 10 11) (.g
  11 39 4))) (.g 4 10 8)) (.s 21 59) (.g 8 19 4)) (.s 5 21) (.g 19 19 5))) (.g 20 26 4)) (.s 21
  21) (.g 4 42 4)) (.s 2 21) (.g 23 23 4)) (.n 74 (.n 73 (.s 1 73) (.n 75 (.s 1 74) (.s 2 73) (.g
  4 39 4)) (.g 20 21 4)) (.s 6 74) (.g 21 21 4)))) (.n 42 (.n 82 (.s 40 42) (.s 2 80) (.n 46 (.n
  23 (.s 23 23) (.n 25 (.n 26 (.s 1 25) (.n 21 (.s 21 21) (.s 2 21) (.n 29 (.n 57 (.n 30 (.s 1 29)
  (.n 56 (.s 1 56) (.s 26 30) (.g 4 20 4)) (.g 20 30 4)) (.s 23 57) (.g 4 21 4)) (.s 6 23) (.g 21
  29 4))) (.g 20 26 4)) (.s 2 23) (.g 25 25 4)) (.g 23 23 4)) (.s 2 46) (.g 4 46 4))) (.s 6 42)
  (.g 4 42 4)) (.n 8 (.n 5 (.s 3 5) (.n 7 (.s 1 7) (.s 2 5) (.g 7 39 4)) (.g 4 4 5)) (.s 2 6) (.g
  8 8 4)))

def tree10_85_46 : Tree :=
  .n 39 (.s 1 39) (.n 41 (.s 1 40) (.s 2 39) (.n 37 (.n 77 (.s 37 40) (.n 38 (.s 1 37) (.s 38 39)
  (.n 3 (.s 3 37) (.n 74 (.s 37 37) (.s 3 74) (.g 4 38 4)) (.g 3 3 4))) (.g 4 41 4)) (.s 2 37) (.n
  78 (.n 77 (.s 1 77) tree10_85_41 (.g 4 41 4)) (.s 39 39) tree10_85_42))) (.n 20 (.s 20 20)
  tree10_85_44 (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 41 (.s 1 40) (.n 80 (.s 40 40) (.n
  83 (.n 84 (.s 1 83) (.n 42 (.n 48 (.s 6 42) (.n 43 (.s 1 42) (.s 2 41) (.n 7 (.s 1 6) (.s 7 41)
  (.g 4 7 4))) (.g 4 4 5)) (.s 42 42) (.g 5 5 4)) (.g 5 39 5)) (.s 3 80) (.g 4 39 5)) (.g 20 20
  5)) (.g 4 5 4))) (.g 3 4 4)) (.n 3 (.n 80 (.s 40 40) tree10_85_45 (.n 8 (.n 5 (.s 3 5) (.n 7 (.s
  1 7) (.s 2 5) (.g 4 20 7)) (.g 20 20 5)) (.s 2 6) (.g 8 8 8))) (.s 3 3) (.g 3 4 4)) (.n 74 (.n
  75 (.s 1 74) (.n 77 (.n 3 (.s 3 74) (.n 72 (.n 73 (.s 1 72) (.s 2 73) (.n 5 (.s 5 72) (.s 2 3)
  (.g 5 20 6))) (.s 3 72) (.g 20 20 4)) (.g 3 4 4)) (.s 2 75) (.g 6 39 4)) (.g 4 39 4)) (.n 72 (.n
  3 (.n 75 (.s 3 72) (.n 37 (.s 3 37) (.s 37 37) (.n 73 (.s 1 72) (.s 2 73) (.g 4 37 4))) (.g 4 39
  4)) (.n 77 (.n 5 (.s 5 72) (.s 2 3) (.n 76 (.s 1 76) (.s 2 74) (.g 5 39 4))) (.s 3 74) (.g 6 39
  4)) (.g 3 4 4)) (.s 2 72) (.g 20 20 4)) (.g 6 20 6))))

def tree10_85_47 : Tree :=
  .n 8 (.n 16 (.s 8 8) (.n 32 (.s 8 32) (.s 16 16) (.n 20 (.s 20 20) (.n 10 (.n 18 (.s 8 10) (.s 2
  16) (.n 5 (.s 5 5) (.n 30 (.s 10 30) (.n 3 (.n 6 (.s 3 3) (.n 13 (.s 3 10) (.n 37 (.s 3 37) (.n
  12 (.n 50 (.s 10 40) (.s 13 37) (.n 24 (.s 12 12) (.s 6 24) (.g 18 24 1))) (.s 6 6) (.g 12 12
  1)) (.g 1 4 4)) (.g 1 4 1)) (.g 4 6 1)) (.s 2 3) (.g 4 4 3)) (.g 4 18 1)) (.g 5 5 1))) (.s 10
  10) (.g 1 1 1)) (.g 4 20 1))) (.g 4 4 1)) (.n 10 (.n 16 (.n 6 (.s 6 10) (.s 2 6) (.n 20 (.s 10
  10) (.n 56 (.s 16 40) (.n 18 (.n 58 (.s 18 40) (.s 2 56) (.g 4 6 6)) (.s 2 18) (.g 4 6 1)) (.g 4
  4 6)) (.g 6 6 1))) (.s 8 8) (.g 4 4 1)) (.s 2 8) (.g 1 1 1)) (.n 20 (.s 20 20) (.n 80 (.s 40 40)
  (.n 10 (.n 3 (.n 13 (.s 3 10) (.n 37 (.s 3 37) (.n 17 (.n 24 (.n 41 (.s 17 24) (.n 7 (.s 3 7)
  (.s 7 13) (.n 43 (.s 3 40) (.s 2 41) (.g 4 7 4))) (.g 1 8 4)) (.s 13 24) (.g 8 8 1)) (.s 17 20)
  (.g 1 8 1)) (.g 1 4 4)) (.g 1 4 1)) (.n 17 (.n 34 (.s 17 17) (.n 37 (.n 5 (.s 5 5) (.s 2 3) (.n
  77 (.s 37 40) (.s 3 77) (.g 5 8 8))) (.s 3 34) (.g 1 4 4)) (.g 1 1 4)) (.s 3 17) (.g 1 8 1)) (.n
  30 (.s 10 30) (.n 28 (.n 12 (.s 12 28) (.n 14 (.s 14 14) (.s 2 12) (.g 3 3 1)) (.g 1 3 1)) (.s 2
  28) (.g 1 3 3)) (.g 3 3 3))) (.s 10 10) (.g 1 1 1)) (.g 8 8 8)) (.g 4 8 1))

def tree10_85_48 : Tree :=
  .n 6 (.s 1 5) (.n 25 (.s 5 20) (.s 6 19) (.n 3 (.n 8 (.s 3 5) (.s 2 6) (.n 80 (.n 17 (.s 3 17)
  (.s 2 17) (.n 85 (.s 5 80) (.n 66 (.n 61 (.s 5 61) (.n 65 (.s 1 65) (.n 79 (.s 1 79) (.s 6 79)
  (.n 83 (.s 3 80) (.s 2 83) (.n 34 (.n 39 (.s 5 34) (.n 22 (.n 26 (.n 11 (.s 11 11) (.n 48 (.s 22
  26) (.n 63 (.s 3 63) (.s 2 61) (.n 14 (.s 14 20) (.n 47 (.n 53 (.n 54 (.s 1 53) (.s 6 48) (.n 50
  (.s 3 47) (.s 2 48) (.n 9 (.n 18 (.s 9 9) (.n 43 (.s 9 34) (.s 18 43) (.g 4 43 4)) (.g 4 18 4))
  (.s 2 9) (.g 9 9 4)))) (.s 14 39) (.g 4 17 4)) (.s 14 47) (.g 4 47 4)) (.g 14 17 4))) (.g 8 8
  4)) (.g 4 11 8)) (.s 26 39) (.g 21 26 4)) (.s 22 39) (.g 22 25 4)) (.g 8 39 4)) (.s 6 34) (.g 17
  34 4)))) (.g 8 25 4)) (.g 4 25 4)) (.s 19 66) (.g 17 17 4)) (.g 4 17 8))) (.s 40 40) (.g 8 8
  8))) (.s 3 3) (.n 38 (.n 39 (.s 1 38) (.n 33 (.s 5 33) (.s 6 33) (.n 37 (.s 1 37) (.s 2 37) (.n
  10 (.s 5 5) (.n 9 (.n 30 (.n 49 (.n 60 (.s 30 30) (.n 68 (.s 30 38) (.n 66 (.n 58 (.s 9 49) (.s
  2 58) (.n 17 (.s 17 49) (.s 2 17) (.g 17 17 3))) (.s 2 66) (.g 21 21 3)) (.g 3 33 4)) (.g 3 33
  3)) (.s 10 39) (.g 4 21 3)) (.s 10 30) (.g 3 3 3)) (.s 9 10) (.g 4 9 3)) (.g 3 10 3)))) (.g 3 4
  4)) (.s 2 38) (.g 3 3 4)))) (.n 59 (.n 58 (.s 1 58) (.n 60 (.s 1 59) (.s 2 58) (.g 6 6 6)) (.g 4
  6 6)) (.s 19 40) (.g 6 21 4))

def tree10_85_49 : Tree :=
  .n 5 tree10_85_48 (.n 10 (.s 10 10) (.s 5 5) (.n 6 (.n 3 (.s 3 3) (.s 2 3) (.n 38 (.n 32 (.s 6
  32) (.n 37 (.s 1 37) (.s 5 32) (.g 3 10 3)) (.g 4 4 3)) (.s 2 38) (.g 4 10 3))) (.n 46 (.n 45
  (.s 1 45) (.s 5 40) (.n 3 (.n 17 (.s 3 17) (.s 2 17) (.n 59 (.n 13 (.s 13 46) (.s 6 13) (.n 49
  (.s 3 46) (.n 9 (.n 55 (.s 9 46) (.s 6 49) (.g 10 13 4)) (.s 9 40) (.g 4 9 4)) (.g 4 13 4))) (.s
  19 40) (.g 10 17 4))) (.s 2 3) (.g 3 10 4))) (.s 6 40) (.g 4 10 4)) (.n 42 (.n 59 (.n 62 (.s 20
  42) (.n 60 (.s 1 59) (.s 2 60) (.g 6 6 6)) (.g 4 10 6)) (.s 19 40) (.g 6 21 4)) (.s 2 40) (.g 4
  6 4)))) (.n 42 (.n 41 (.s 1 41) (.n 22 (.s 20 22) (.s 19 22) (.n 59 (.n 84 (.s 42 42) (.n 65 (.n
  43 (.s 1 42) (.s 2 41) (.n 80 (.n 79 (.s 1 79) (.n 81 (.s 1 80) (.s 2 79) (.n 44 (.n 45 (.s 1
  44) (.n 36 (.s 36 44) (.n 9 (.n 48 (.n 50 (.s 9 50) (.n 74 (.s 9 65) (.n 57 (.s 9 48) (.n 37 (.n
  7 (.s 7 37) (.s 7 50) (.g 4 7 4)) (.s 37 37) (.g 4 37 5)) (.g 4 21 4)) (.g 21 21 4)) (.g 5 5 5))
  (.s 36 48) (.g 4 4 5)) (.s 9 36) (.g 4 5 9)) (.g 5 36 5)) (.g 4 45 4)) (.s 40 44) (.g 5 44 4)))
  (.g 4 43 4)) (.s 40 40) (.g 5 43 4))) (.s 19 65) (.g 4 21 5)) (.g 22 22 5)) (.s 19 40) (.g 5 22
  4))) (.g 4 5 4)) (.s 2 40) (.g 5 5 4))

def tree10_85_50 : Tree :=
  .n 57 (.n 58 (.s 1 57) (.s 2 56) (.n 6 (.s 1 5) (.n 62 (.s 5 57) (.s 6 56) (.n 15 (.s 5 15) (.n
  13 (.n 7 (.s 7 13) (.n 26 (.s 13 13) (.n 22 (.n 11 (.s 11 11) (.s 11 15) (.g 11 19 4)) (.s 7 15)
  (.g 4 22 4)) (.g 4 26 4)) (.g 7 19 4)) (.s 2 13) (.g 13 13 4)) (.g 15 15 4))) (.g 4 6 6))) (.n
  55 (.n 54 (.s 1 54) (.s 2 54) (.n 3 (.n 17 (.s 3 17) (.s 17 40) (.n 58 (.s 3 55) (.s 2 56) (.n 6
  (.s 1 5) (.n 8 (.s 3 5) (.s 2 6) (.n 59 (.n 80 (.n 50 (.s 5 50) (.s 6 50) (.n 10 (.s 5 5) (.n 66
  (.n 7 (.s 7 59) (.n 14 (.s 14 66) (.s 7 7) (.g 4 14 4)) (.g 7 19 4)) (.s 10 56) (.g 17 17 4))
  (.g 8 10 4))) (.s 40 40) (.g 8 8 8)) (.s 2 57) (.g 8 19 4))) (.g 4 6 6)))) (.n 6 (.s 1 5) (.s 3
  3) (.n 60 (.s 5 55) (.s 3 57) (.g 6 6 6))) (.g 3 19 4))) (.s 2 55) (.g 4 19 4)) (.n 6 (.s 1 5)
  (.n 21 (.s 1 20) (.n 15 (.s 5 15) (.s 6 15) (.n 62 (.n 10 (.s 5 5) (.n 66 (.n 42 (.s 20 42) (.s
  2 40) (.n 3 (.n 61 (.s 1 61) (.s 21 40) (.n 25 (.s 5 20) (.n 31 (.s 31 31) (.s 6 25) (.n 82 (.s
  20 62) (.n 46 (.s 20 46) (.s 6 40) (.n 8 (.s 3 5) (.s 2 6) (.n 72 (.n 76 (.n 80 (.n 71 (.s 1 71)
  (.n 14 (.s 14 62) (.n 7 (.n 55 (.s 7 55) (.n 23 (.s 3 20) (.s 2 21) (.n 63 (.s 1 62) (.n 65 (.s
  1 65) (.s 2 63) (.n 18 (.s 18 62) (.n 74 (.n 73 (.s 1 72) (.s 2 71) (.n 37 (.s 37 37) (.s 18 37)
  (.g 4 37 4))) (.s 18 56) (.g 19 23 4)) (.g 15 18 4))) (.g 8 23 4))) (.g 4 19 4)) (.s 7 7) (.g 7
  7 4)) (.g 14 15 4)) (.g 8 31 4)) (.s 2 80) (.g 8 8 8)) (.s 6 76) (.g 4 8 8)) (.s 10 72) (.g 4 4
  8)))) (.g 19 31 4))) (.g 4 25 4))) (.s 3 3) (.g 3 15 3))) (.s 10 56) (.g 15 19 4)) (.g 10 15 4))
  (.s 6 56) (.g 15 15 4))) (.g 4 21 4)) (.g 6 19 4))

def tree10_85_51 : Tree :=
  .n 5 (.n 56 (.n 55 (.s 1 55) (.n 15 (.s 5 15) (.s 15 40) (.n 51 (.s 5 51) (.n 57 (.s 1 56) (.s 2
  55) (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 21 (.s 1 20) (.n 61 (.s 5 56) (.s 6 55) (.n 25 (.s 5 20)
  (.n 76 (.s 20 56) (.s 21 55) (.n 8 (.n 3 (.s 3 5) (.s 3 3) (.n 26 (.n 30 (.s 26 30) (.s 10 30)
  (.g 3 3 3)) (.s 25 26) (.g 26 26 3))) (.s 2 6) (.g 4 8 8))) (.g 4 25 4))) (.g 4 21 4)) (.g 10 15
  4)) (.g 6 19 4))) (.g 4 15 4))) (.g 4 19 4)) tree10_85_50 (.n 6 (.s 1 5) (.n 12 (.n 8 (.s 8 12)
  (.s 2 6) (.n 80 (.n 7 (.s 5 7) (.n 13 (.s 1 12) (.s 6 7) (.n 11 (.s 1 11) (.n 81 (.s 1 80) (.n
  70 (.n 58 (.s 12 58) (.n 64 (.n 59 (.s 5 59) (.n 48 (.n 53 (.s 5 48) (.s 6 53) (.g 8 13 4)) (.s
  11 48) (.g 8 8 4)) (.g 8 19 4)) (.s 6 58) (.g 13 19 4)) (.g 13 13 4)) (.s 11 70) (.g 19 19 4))
  (.g 4 13 8)) (.g 11 13 4))) (.n 46 (.n 17 (.s 5 12) (.n 75 (.s 5 75) (.n 58 (.s 12 46) (.s 17
  58) (.g 7 19 4)) (.g 4 7 8)) (.g 7 17 4)) (.s 6 40) (.g 7 7 4))) (.s 40 40) (.g 8 8 8))) (.s 6
  6) (.g 12 12 4)) (.g 4 4 6))) (.n 10 (.s 10 10) (.s 5 5) (.n 6 (.n 3 (.s 3 3) (.s 2 3) (.n 38
  (.n 32 (.s 6 32) (.n 37 (.s 1 37) (.s 5 32) (.g 3 10 3)) (.g 4 4 3)) (.s 2 38) (.g 4 10 3))) (.n
  46 (.n 45 (.s 1 45) (.s 5 40) (.n 3 (.n 7 (.n 8 (.s 1 7) (.s 2 6) (.n 80 (.n 81 (.s 1 80) (.n 79
  (.s 1 79) (.s 2 79) (.n 39 (.s 7 39) (.n 37 (.n 44 (.s 7 37) (.s 5 39) (.g 4 8 4)) (.s 2 37) (.g
  10 37 4)) (.g 8 39 4))) (.g 4 45 4)) (.s 40 40) (.g 8 8 8))) (.s 2 5) (.n 43 (.s 3 43) (.n 49
  (.s 3 46) (.s 6 43) (.g 7 10 4)) (.g 4 7 4))) (.s 2 3) (.g 3 10 4))) (.s 6 40) (.g 4 10 4)) (.n
  42 (.n 62 (.s 20 42) (.n 57 (.n 56 (.s 1 56) (.n 58 (.s 1 57) (.s 2 56) (.g 4 6 6)) (.g 4 4 6))
  (.s 5 57) (.g 6 19 4)) (.g 4 10 6)) (.s 2 40) (.g 4 6 4)))) (.n 42 (.n 41 (.s 1 41) (.n 43 (.s 1
  42) (.s 2 41) (.n 80 (.n 79 (.s 1 79) (.n 38 (.s 38 42) (.s 2 38) (.n 82 (.n 83 (.s 1 82) (.n 81
  (.s 1 80) (.s 2 79) (.n 22 (.s 20 22) (.n 11 (.n 63 (.n 9 (.s 9 11) (.n 74 (.s 11 63) (.s 9 74)
  (.g 4 38 4)) (.g 4 5 9)) (.s 22 41) (.g 4 19 5)) (.s 11 11) (.g 11 38 4)) (.g 19 22 5))) (.g 5
  38 5)) (.s 41 41) (.g 4 38 5))) (.g 4 43 4)) (.s 40 40) (.g 5 43 4))) (.g 4 5 4)) (.s 2 40) (.g
  5 5 4))

def tree10_85_52 : Tree :=
  .n 32 (.n 74 (.s 32 42) (.n 33 (.s 1 32) (.s 33 41) (.n 5 (.n 6 (.s 1 5) (.n 85 (.s 5 80) (.s 6
  79) (.g 20 33 4)) (.g 6 43 4)) (.s 5 74) (.g 4 33 5))) (.g 4 38 4)) (.n 72 (.n 8 (.s 8 72) (.s 8
  32) (.n 9 (.n 30 (.s 30 42) (.s 2 30) (.n 73 (.s 1 72) (.s 32 41) (.n 21 (.s 21 21) (.n 33 (.s 9
  33) (.n 11 (.n 19 (.n 7 (.n 6 (.s 1 6) (.n 3 (.n 45 (.s 3 42) (.n 13 (.n 29 (.s 13 29) (.n 31
  (.s 11 31) (.s 2 29) (.n 14 (.s 1 13) (.n 18 (.s 1 18) (.s 14 18) (.g 18 31 4)) (.g 14 31 4)))
  (.g 20 29 4)) (.s 13 32) (.g 4 13 8)) (.g 4 45 4)) (.s 3 3) (.g 3 3 3)) (.g 6 43 4)) (.s 7 33)
  (.g 4 7 4)) (.s 2 19) (.g 19 30 4)) (.s 11 21) (.g 11 30 4)) (.g 8 33 4)) (.g 20 21 4)))) (.s 9
  32) (.g 4 9 8))) (.s 32 40) (.g 20 20 4)) (.n 84 (.s 42 42) (.n 5 (.n 6 (.s 1 5) (.n 3 (.n 45
  (.s 3 42) (.n 47 (.s 5 42) (.s 2 45) (.n 83 (.s 3 80) (.n 85 (.s 5 80) (.s 2 83) (.n 10 (.s 5 5)
  (.n 21 (.s 21 21) (.n 11 (.n 15 (.n 8 (.s 3 5) (.s 2 6) (.n 44 (.n 29 (.s 15 29) (.n 33 (.s 11
  33) (.n 7 (.n 31 (.s 11 31) (.s 2 29) (.n 18 (.s 3 15) (.n 22 (.s 7 15) (.s 18 22) (.g 22 31 4))
  (.g 18 31 4))) (.s 7 33) (.g 4 7 4)) (.g 20 33 4)) (.g 20 29 4)) (.s 40 44) (.g 4 8 4))) (.s 6
  15) (.g 15 38 4)) (.s 10 11) (.g 4 11 4)) (.g 21 32 4)) (.g 10 43 4))) (.g 4 47 4))) (.g 4 45
  4)) (.s 3 3) (.g 4 4 3)) (.g 6 43 4)) (.s 5 79) (.g 5 32 5)) (.g 20 32 4))

def tree10_85_53 : Tree :=
  .n 77 (.n 3 (.s 3 77) (.n 43 (.s 1 42) (.s 3 40) (.n 79 (.s 1 79) (.n 76 (.s 1 76) (.s 3 76) (.n
  6 (.n 74 (.s 6 74) (.n 72 (.n 8 (.s 8 72) (.n 81 (.s 1 80) (.s 2 79) (.n 11 (.n 22 (.s 11 11)
  (.n 24 (.n 5 (.s 1 5) (.s 2 3) (.n 18 (.s 6 18) (.s 18 22) (.g 18 18 5))) (.s 2 22) (.g 20 24
  4)) (.g 22 22 4)) (.s 3 8) (.g 11 38 4))) (.g 4 8 8)) (.s 2 72) (.g 20 20 4)) (.g 4 38 4)) (.s 3
  3) (.g 6 38 4))) (.g 4 43 4))) (.g 3 3 4)) (.n 79 (.s 1 79) (.s 2 77) (.n 43 (.s 1 42) (.n 3 (.n
  41 (.s 1 41) (.s 2 41) (.n 6 (.s 3 3) (.n 45 (.s 3 42) (.s 2 43) (.n 81 (.s 1 80) (.n 83 (.s 3
  80) (.s 2 81) (.n 5 (.n 10 (.s 5 5) (.n 47 (.s 5 42) (.n 7 (.n 8 (.s 1 7) (.s 2 6) (.n 39 (.s 3
  39) (.n 78 (.n 37 (.s 5 37) (.s 2 37) (.n 73 (.s 5 73) (.n 75 (.s 3 75) (.s 2 73) (.n 35 (.s 7
  35) (.n 74 (.n 12 (.s 5 7) (.s 2 10) (.n 84 (.s 42 42) (.n 11 (.n 44 (.n 31 (.s 11 31) (.n 21
  (.s 21 21) (.s 10 21) (.n 30 (.s 30 44) (.s 10 30) (.g 21 30 4))) (.g 12 31 4)) (.s 40 44) (.g 4
  8 4)) (.s 11 73) (.g 4 11 8)) (.g 8 12 8))) (.s 35 39) (.g 4 38 4)) (.g 8 35 4))) (.g 4 37 4)))
  (.s 39 39) (.g 8 38 4)) (.g 8 39 4))) (.s 7 40) (.g 7 20 7)) (.g 4 47 4)) (.g 10 41 4)) (.n 7
  (.n 10 (.s 3 7) (.s 5 5) (.g 10 41 4)) (.s 2 5) (.g 7 20 7)) (.g 4 5 4))) (.g 4 45 4))) (.g 6 41
  4))) (.s 3 40) (.g 3 3 4)) (.g 4 43 4))) (.n 41 (.s 1 41) (.n 43 (.s 1 42) (.s 2 41) (.n 79 (.s
  1 79) (.n 81 (.s 1 80) (.s 2 79) tree10_85_52) (.g 4 43 4))) (.g 4 41 4))

def tree10_85_54 : Tree :=
  .n 37 (.n 74 (.s 37 37) (.n 9 (.n 72 (.n 76 (.n 34 (.s 3 34) (.s 6 34) (.n 43 (.s 37 43) (.s 40
  43) (.n 10 (.s 1 9) (.n 79 (.s 1 79) (.n 5 (.n 64 (.n 39 (.s 37 39) (.s 39 40) (.n 14 (.s 5 9)
  (.n 75 (.s 1 75) (.n 7 (.n 16 (.s 7 9) (.s 2 14) (.n 65 (.s 1 64) (.s 10 65) (.n 35 (.s 35 37)
  (.s 35 40) (.n 18 (.s 9 9) (.n 71 (.s 1 71) (.n 56 (.n 19 (.s 19 37) (.n 29 (.n 52 (.n 30 (.s 1
  29) (.s 10 30) (.n 23 (.s 23 29) (.n 66 (.s 29 37) (.n 41 (.n 48 (.s 7 41) (.s 18 48) (.g 4 12
  4)) (.s 18 23) (.g 4 41 4)) (.g 4 30 4)) (.g 23 30 4))) (.s 19 52) (.g 4 16 4)) (.s 10 19) (.g 4
  29 4)) (.g 19 34 4)) (.s 18 56) (.g 4 20 4)) (.g 4 35 4)) (.g 18 35 4))))) (.s 7 7) (.g 4 7 4))
  (.g 4 39 4)) (.g 14 39 4))) (.s 10 64) (.g 12 20 4)) (.s 5 5) (.g 5 5 4)) (.g 4 43 4)) (.g 10 43
  4)))) (.s 2 74) (.g 4 8 8)) (.s 2 72) (.g 20 20 4)) (.s 9 74) (.g 4 9 8)) (.g 4 38 4)) (.n 22
  (.n 11 (.s 11 11) (.n 5 (.n 17 (.s 5 17) (.s 6 11) (.g 4 17 8)) (.s 5 6) (.g 5 5 4)) (.g 11 38
  4)) (.n 11 (.n 15 (.n 44 (.n 33 (.s 11 33) (.n 45 (.s 1 44) (.n 5 (.n 49 (.s 5 44) (.n 9 (.n 18
  (.s 3 15) (.s 18 22) (.n 35 (.s 9 35) (.s 2 33) (.g 18 35 4))) (.s 9 40) (.g 4 9 8)) (.g 4 49
  4)) (.s 5 40) (.g 5 5 4)) (.g 4 45 4)) (.g 12 33 4)) (.s 22 22) (.g 4 8 4)) (.s 15 22) (.g 15 38
  4)) (.s 11 11) (.g 11 38 4)) (.n 31 (.n 62 (.s 31 31) (.n 25 (.n 56 (.s 25 31) (.s 6 56) (.g 4
  20 4)) (.s 25 37) (.g 20 25 4)) (.g 8 22 4)) (.s 6 31) (.g 22 31 4))) (.g 8 37 4)

def tree10_85_55 : Tree :=
  .n 70 (.n 10 (.s 10 70) (.n 35 (.s 35 35) (.n 5 (.n 71 (.s 1 70) (.s 6 71) (.n 67 (.s 3 67) (.s
  10 67) (.n 22 (.n 11 (.s 11 11) (.n 9 (.n 13 (.s 9 13) (.s 2 11) (.g 13 38 4)) (.s 2 9) (.g 9 38
  4)) (.g 4 11 8)) (.n 11 (.n 13 (.n 44 (.n 31 (.s 13 31) (.n 18 (.s 5 13) (.s 18 22) (.n 33 (.s
  11 33) (.s 2 31) (.g 18 33 4))) (.g 4 31 4)) (.s 22 22) (.g 4 8 4)) (.s 13 22) (.g 13 38 4)) (.s
  11 11) (.g 4 11 8)) (.n 29 (.n 58 (.s 29 29) (.n 19 (.n 48 (.s 19 29) (.s 10 48) (.g 4 12 4))
  (.s 19 58) (.g 19 20 4)) (.g 4 22 4)) (.s 6 29) (.g 22 29 4))))) (.s 5 5) (.g 4 5 4)) (.g 12 35
  4)) (.g 10 41 4)) (.n 11 (.n 15 (.n 35 (.n 72 (.n 76 (.n 10 (.s 1 10) (.n 5 (.n 60 (.n 30 (.s 5
  30) (.s 10 30) (.n 45 (.s 15 45) (.s 40 45) (.n 71 (.s 1 71) (.s 6 71) (.n 75 (.s 1 75) (.s 2
  75) (.n 37 (.s 35 37) (.s 37 40) (.n 14 (.s 1 14) (.n 73 (.s 1 72) (.n 56 (.n 21 (.s 21 35) (.n
  19 (.n 27 (.n 52 (.n 26 (.s 1 26) (.s 14 26) (.n 25 (.s 25 27) (.n 62 (.s 27 35) (.n 39 (.n 48
  (.n 44 (.s 5 39) (.n 9 (.s 9 39) (.n 54 (.s 15 39) (.s 10 44) (.n 18 (.s 1 18) (.s 9 9) (.g 4 18
  4))) (.g 4 9 4)) (.g 4 8 4)) (.s 14 48) (.g 4 12 4)) (.s 14 25) (.g 4 39 4)) (.g 4 26 4)) (.g 25
  26 4))) (.s 21 52) (.g 8 12 4)) (.s 6 21) (.g 12 27 4)) (.s 2 19) (.g 19 20 4)) (.g 21 30 4))
  (.s 14 56) (.g 4 20 4)) (.g 4 37 4)) (.g 14 37 4))))))) (.s 10 60) (.g 8 20 4)) (.s 5 5) (.g 4 5
  4)) (.g 10 41 4)) (.s 6 70) (.g 4 8 8)) (.s 2 70) (.g 20 20 4)) (.s 35 35) (.g 12 35 4)) (.s 15
  70) (.g 4 15 8)) (.s 11 70) (.g 4 11 8)) (.n 34 (.n 31 (.s 3 31) (.n 9 (.n 10 (.s 1 9) (.n 18
  (.s 9 9) (.n 43 (.s 9 34) (.n 30 (.n 13 (.n 74 (.n 26 (.s 13 13) (.n 44 (.s 30 44) (.s 18 26)
  (.g 4 8 4)) (.g 12 26 4)) (.s 31 43) (.g 4 38 4)) (.s 13 18) (.g 13 38 4)) (.s 10 30) (.g 8 30
  4)) (.g 4 43 4)) (.g 18 20 4)) (.g 10 41 4)) (.s 9 31) (.g 9 38 4)) (.g 20 31 4)) (.s 6 34) (.g
  4 34 4))

def tree10_85_56 : Tree :=
  .n 38 (.n 76 (.s 38 38) (.n 78 (.n 82 (.n 44 (.s 38 44) (.n 46 (.s 38 46) (.s 2 44) (.n 31 (.n 7
  (.s 7 31) (.n 37 (.s 1 37) (.s 7 37) (.n 77 (.s 1 77) (.n 47 (.s 31 47) (.s 7 40) (.n 83 (.s 1
  82) (.s 6 77) (.g 4 47 4))) (.g 8 37 4))) (.g 7 7 4)) (.n 37 (.s 1 37) (.s 6 31) (.n 77 (.s 1
  77) (.n 75 (.s 3 75) (.s 2 75) (.n 35 (.s 3 35) (.n 5 (.n 79 (.s 1 78) (.s 2 77) (.n 83 (.s 1
  82) (.s 6 77) (.n 9 (.n 14 (.s 5 9) (.n 47 (.s 9 38) (.n 7 (.n 33 (.s 5 33) (.s 2 31) (.n 18 (.s
  9 9) (.n 29 (.s 9 29) (.s 2 29) (.n 22 (.n 65 (.n 11 (.s 11 11) (.n 56 (.s 9 56) (.n 13 (.s 9
  13) (.s 2 11) (.n 58 (.s 7 58) (.s 2 56) (.g 13 13 4))) (.g 4 20 4)) (.g 4 11 8)) (.s 18 47) (.g
  4 29 4)) (.s 18 22) (.g 22 29 4))) (.g 18 33 4))) (.s 7 7) (.g 7 7 4)) (.g 4 47 4)) (.g 14 37
  4)) (.s 9 31) (.g 9 42 4)))) (.s 5 35) (.g 5 5 4)) (.g 8 35 4))) (.g 8 37 4))) (.n 83 (.s 1 82)
  (.n 7 (.n 10 (.s 3 7) (.n 5 (.n 85 (.s 1 84) (.s 2 83) (.n 22 (.n 33 (.s 5 33) (.n 11 (.s 11 11)
  (.s 11 33) (.g 11 42 4)) (.g 20 33 4)) (.s 22 22) (.g 22 31 4))) (.s 5 5) (.g 5 5 4)) (.g 4 10
  4)) (.s 7 76) (.g 7 7 4)) (.g 20 31 4)))) (.g 4 8 4)) (.s 6 76) (.g 8 42 4)) (.s 2 76) (.g 4 42
  4)) (.g 4 8 8)) (.s 2 38) (.n 12 (.n 72 (.s 12 72) (.n 74 (.n 78 (.n 66 (.s 12 66) (.s 6 66) (.n
  5 (.n 17 (.s 5 12) (.n 11 (.s 1 11) (.s 6 11) (.n 79 (.s 1 78) (.n 81 (.s 1 80) (.s 2 79) (.g 11
  38 4)) (.g 4 11 8))) (.g 17 17 4)) (.n 10 (.s 10 74) (.s 5 5) (.n 24 (.s 12 12) (.n 26 (.n 48
  (.s 26 48) (.s 24 24) (.g 8 8 4)) (.s 2 24) (.g 8 26 4)) (.g 10 24 4))) (.g 5 5 4))) (.s 6 72)
  (.g 4 42 4)) (.s 2 72) (.g 4 38 4)) (.g 20 20 4)) (.s 6 6) (.n 83 (.s 1 83) (.n 77 (.s 3 77) (.s
  6 77) (.n 81 (.s 1 80) (.s 2 81) (.n 85 (.s 1 84) (.s 2 83) tree10_85_54))) (.n 41 (.n 39 (.s 39
  41) (.n 43 (.s 41 43) (.n 82 (.s 41 41) (.s 39 43) (.g 8 42 4)) (.g 8 43 4)) (.g 12 39 4)) (.n
  39 (.n 43 (.n 82 (.s 39 43) (.s 41 41) (.g 8 42 4)) (.s 2 41) (.g 8 43 4)) (.s 2 39) (.g 12 39
  4)) (.n 77 (.s 3 77) (.n 81 (.s 1 80) (.n 85 (.s 1 84) (.n 79 (.s 1 79) (.s 2 77) tree10_85_55)
  (.g 12 41 4)) (.g 8 41 4)) (.g 4 41 4)))))

def tree10_85_57 : Tree :=
  .n 39 (.s 39 39) (.n 41 (.s 3 41) (.s 2 39) (.n 77 (.s 1 77) (.n 81 (.s 1 80) (.n 79 (.s 1 78)
  (.s 2 77) (.n 7 (.n 43 (.s 1 43) (.n 75 (.s 3 75) (.s 2 75) (.n 83 (.s 1 82) (.s 2 81) (.n 10
  (.s 3 7) (.n 47 (.s 3 44) (.n 5 (.n 74 (.n 37 (.s 7 37) (.s 2 37) (.n 14 (.s 7 7) (.n 73 (.s 1
  73) (.n 70 (.n 11 (.n 35 (.s 35 35) (.n 71 (.s 1 70) (.s 2 71) (.n 12 (.s 1 11) (.s 2 10) (.n 49
  (.s 5 44) (.s 2 47) (.n 30 (.s 30 44) (.s 10 30) (.n 21 (.n 23 (.s 21 23) (.n 13 (.n 17 (.n 66
  (.n 31 (.s 13 31) (.n 27 (.s 17 27) (.n 26 (.s 5 21) (.s 14 26) (.n 62 (.n 63 (.s 1 62) (.s 10
  63) (.n 16 (.s 1 16) (.s 2 14) (.n 33 (.s 11 33) (.s 2 31) (.n 18 (.s 1 17) (.n 69 (.s 1 69) (.n
  15 (.n 65 (.s 1 65) (.s 18 47) (.n 29 (.s 15 29) (.s 2 27) (.g 4 29 4))) (.s 15 69) (.g 15 16
  4)) (.g 4 33 4)) (.g 18 33 4))))) (.s 23 39) (.g 4 26 4))) (.g 12 27 4)) (.g 8 31 4)) (.s 23 43)
  (.g 4 30 4)) (.s 6 17) (.g 17 30 4)) (.s 10 13) (.g 4 13 4)) (.g 20 23 4)) (.s 14 21) (.g 21 30
  4)))))) (.g 8 35 4)) (.s 11 73) (.g 4 11 8)) (.s 14 70) (.g 4 34 4)) (.g 4 37 4)) (.g 14 37 4)))
  (.s 10 74) (.g 4 38 4)) (.s 5 5) (.g 4 5 4)) (.g 4 47 4)) (.g 10 41 4)))) (.g 4 43 4)) (.s 7 77)
  (.g 7 8 8))) (.g 8 41 4)) (.g 4 41 4))) (.n 75 (.s 3 75) (.n 79 (.s 1 78) (.n 5 (.n 77 (.s 1 77)
  (.s 2 75) (.n 9 (.n 81 (.s 1 80) (.s 2 79) (.n 10 (.s 1 9) (.n 74 (.n 37 (.s 37 37) (.n 85 (.s 3
  82) (.s 6 79) (.n 14 (.s 5 9) (.n 70 (.n 73 (.s 1 73) (.s 2 73) (.n 12 (.s 3 9) (.s 2 10) (.n 35
  (.s 9 35) (.s 2 35) (.n 18 (.s 9 9) (.n 71 (.s 1 70) (.n 19 (.n 13 (.n 25 (.s 19 25) (.n 11 (.n
  15 (.n 29 (.s 15 29) (.n 30 (.s 11 19) (.s 10 30) (.n 23 (.n 22 (.s 1 22) (.s 18 22) (.n 31 (.s
  13 31) (.s 2 29) (.g 22 31 4))) (.s 2 23) (.g 23 30 4))) (.g 12 29 4)) (.s 10 15) (.g 15 34 4))
  (.s 11 14) (.g 11 34 4)) (.g 20 25 4)) (.s 13 71) (.g 4 13 8)) (.s 18 19) (.g 19 34 4)) (.g 4 35
  4)) (.g 18 35 4))))) (.s 14 70) (.g 4 34 4)) (.g 14 39 4))) (.g 8 37 4)) (.s 10 74) (.g 4 38 4))
  (.g 10 39 4))) (.s 9 75) (.g 4 9 8))) (.s 5 79) (.g 5 5 4)) (.g 8 39 4)) (.g 4 39 4))

def tree10_85_58 : Tree :=
  .n 80 (.n 42 (.n 38 (.s 38 42) (.s 2 38) tree10_85_53) (.s 2 40) (.n 6 (.n 5 (.s 1 5) (.n 3 (.s
  3 3) (.s 2 3) (.n 7 (.s 1 6) (.s 2 5) (.g 3 7 4))) (.g 5 5 4)) (.n 8 (.n 72 (.s 8 72) (.n 78 (.n
  70 (.s 8 70) (.s 2 70) (.n 3 (.n 7 (.s 1 7) (.n 5 (.s 3 5) (.s 2 5) (.g 5 5 4)) (.g 7 7 7)) (.s
  3 3) (.g 4 42 3))) (.s 6 72) (.g 4 42 4)) (.g 20 20 4)) (.s 2 6) (.n 3 (.n 84 tree10_85_56 (.n
  44 (.n 78 (.n 82 (.n 34 (.s 34 44) (.s 6 34) (.n 38 (.s 38 44) (.s 2 38) tree10_85_57)) (.s 2
  82) (.g 8 42 4)) (.s 6 78) (.g 4 42 4)) (.s 40 44) (.g 4 8 4)) (.n 12 (.n 9 (.s 3 9) (.n 7 (.n 5
  (.s 5 7) (.n 10 (.s 3 7) (.s 5 5) (.g 10 42 4)) (.g 5 5 4)) (.s 2 7) (.g 8 20 7)) (.g 4 8 9))
  (.s 6 6) (.g 8 12 8))) (.s 3 3) (.n 38 (.n 76 (.s 38 38) (.n 36 (.n 74 (.s 36 38) (.s 2 74) (.g
  8 42 3)) (.s 36 40) (.g 4 8 3)) (.g 4 8 8)) (.s 2 38) (.g 3 3 4)))) (.g 4 6 4))) (.s 40 40) (.n
  7 (.n 8 (.s 1 7) (.n 6 (.s 1 6) (.s 2 6) (.n 16 (.n 42 (.n 26 (.s 16 26) (.n 58 (.s 16 42) (.n
  28 (.n 56 (.s 28 28) (.s 2 56) (.g 4 20 4)) (.s 2 26) (.g 20 28 4)) (.g 6 20 4)) (.g 6 26 6))
  (.s 2 40) (.g 4 6 4)) (.s 8 8) (.g 16 16 6))) (.g 8 8 8)) (.n 5 (.n 9 (.n 8 (.s 1 8) (.n 14 (.s
  5 9) (.s 7 7) (.n 6 (.s 1 5) (.s 2 6) (.n 16 (.n 42 (.n 18 (.s 9 9) (.n 26 (.s 16 26) (.s 8 18)
  (.g 6 26 6)) (.g 14 18 6)) (.s 2 40) (.g 4 6 4)) (.s 8 8) (.g 16 16 6)))) (.g 8 8 8)) (.s 2 7)
  (.g 4 4 9)) (.s 2 5) (.g 20 20 5)) (.g 4 20 7))

def tree10_85_59 : Tree :=
  .n 32 (.n 16 (.s 16 16) (.n 5 (.n 10 (.s 5 5) (.n 37 (.s 5 32) (.n 27 (.s 5 27) (.s 10 27) (.n
  18 (.n 39 (.n 36 (.s 18 18) (.n 34 (.s 5 34) (.s 2 34) (.g 1 1 4)) (.g 1 27 1)) (.s 2 37) (.g 4
  27 1)) (.s 2 16) (.g 1 18 1))) (.g 1 4 4)) (.g 1 1 1)) (.n 10 (.n 20 (.s 10 10) (.s 20 20) (.n 8
  (.n 56 (.n 48 (.s 8 48) (.n 42 (.s 10 32) (.s 2 40) (.n 14 (.n 6 (.s 6 8) (.n 54 (.n 18 (.s 8
  10) (.s 2 16) (.n 46 (.s 8 46) (.s 2 46) (.g 18 20 1))) (.s 6 48) (.g 4 42 1)) (.g 6 6 1)) (.s 2
  14) (.g 14 20 1))) (.g 20 20 1)) (.s 16 40) (.g 4 20 4)) (.s 8 8) (.g 4 8 1))) (.s 5 5) (.g 1 1
  1)) (.n 14 (.n 18 (.s 14 18) (.s 2 16) (.g 5 5 1)) (.s 2 14) (.g 1 5 1))) (.g 4 4 1)) (.n 16 (.n
  34 (.n 8 (.s 8 8) (.s 8 32) (.n 20 (.n 72 (.n 10 (.s 10 10) (.n 38 (.s 34 38) (.s 2 38) (.n 50
  (.s 16 34) (.s 10 40) (.g 4 38 1))) (.g 1 1 1)) (.s 32 40) (.g 4 4 8)) (.s 20 20) (.g 4 8 1)))
  (.s 2 32) (.g 1 1 4)) (.s 16 16) (.g 4 4 1)) (.n 20 (.n 10 (.s 10 10) (.n 12 (.n 8 (.s 8 12) (.s
  2 8) (.n 80 (.n 24 (.s 12 12) (.n 68 (.s 12 68) (.n 16 (.n 48 (.n 28 (.s 12 16) (.s 28 40) (.n
  64 (.s 16 48) (.s 24 40) (.g 28 28 1))) (.s 24 24) (.g 8 32 1)) (.s 16 24) (.g 4 4 1)) (.g 4 32
  4)) (.g 8 8 1)) (.s 40 40) (.g 8 8 8))) (.s 2 10) (.g 12 12 1)) (.g 1 1 1)) (.s 20 20) (.g 4 20
  1))

def tree10_85_60 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 7 (.n 15 (.s 5 15) (.s 3 12) (.n 13 (.s 6 7) (.s 3 10)
  (.n 1 (.s 1 5) (.n 44 (.s 6 44) (.n 43 (.s 7 43) (.s 1 43) (.n 25 (.s 5 20) (.n 11 (.s 5 6) (.s
  1 10) (.n 45 (.s 5 45) (.s 1 44) (.n 4 (.n 16 (.s 4 16) (.n 26 (.s 6 20) (.s 1 25) (.n 8 (.s 4
  4) (.s 8 8) (.g 2 8 2))) (.g 11 16 2)) (.s 1 3) (.g 2 11 4)))) (.g 2 25 2))) (.g 13 15 2)) (.g 1
  13 2)))) (.s 3 7) (.g 7 7 2)) (.g 2 12 2)) (.g 3 3 3)) (.n 3 (.n 12 (.n 7 (.s 5 7) (.n 47 (.s 3
  47) (.s 7 40) (.n 1 (.n 4 (.s 1 3) (.s 4 6) (.n 13 (.s 1 12) (.s 6 7) (.g 2 13 4))) (.s 1 6) (.g
  1 30 2))) (.g 7 7 2)) (.s 6 6) (.g 2 12 2)) (.s 3 3) (.g 3 3 3)) (.n 80 (.n 60 (.s 20 60) (.n 70
  (.s 20 50) (.s 10 60) (.n 3 (.n 8 (.s 3 5) (.n 16 (.n 48 (.n 11 (.s 5 11) (.n 24 (.s 24 24) (.n
  12 (.n 4 (.s 4 12) (.s 4 4) (.n 19 (.s 3 16) (.s 8 11) (.g 19 19 4))) (.s 12 12) (.g 2 12 2))
  (.g 2 6 2)) (.g 11 11 6)) (.s 8 40) (.g 2 30 2)) (.s 8 8) (.g 6 16 6)) (.g 6 8 2)) (.n 7 (.n 12
  (.s 5 7) (.n 27 (.s 7 20) (.n 24 (.n 48 (.s 24 24) (.s 12 48) (.g 2 30 2)) (.s 3 24) (.g 2 6 2))
  (.g 27 27 2)) (.g 2 12 2)) (.s 3 7) (.g 7 7 2)) (.g 3 3 3))) (.g 6 6 6)) (.s 40 40) (.g 2 30 6))

def tree10_85_61 : Tree :=
  .n 7 (.n 4 (.n 1 (.s 1 4) (.n 9 (.s 4 5) (.s 1 9) (.n 27 (.s 7 20) (.n 17 (.n 34 (.s 17 17) (.n
  68 (.n 75 (.s 7 68) (.n 11 (.s 4 7) (.s 1 10) (.n 85 (.s 17 68) (.s 10 75) (.g 2 11 9))) (.g 9
  50 2)) (.s 34 34) (.g 2 50 2)) (.g 9 9 2)) (.s 10 17) (.g 17 17 2)) (.g 2 9 2))) (.n 11 (.s 4 7)
  (.n 12 (.s 5 7) (.n 6 (.n 24 (.s 4 20) (.s 12 12) (.n 3 (.s 3 3) (.n 8 (.s 4 4) (.s 3 8) (.g 8 8
  1)) (.g 2 24 3))) (.s 6 6) (.g 1 1 6)) (.g 2 2 1)) (.g 1 2 1))) (.n 14 (.s 7 7) (.s 4 10) (.n 44
  (.n 80 (.n 36 (.s 36 44) (.s 4 36) (.n 6 (.n 1 (.s 1 5) (.n 3 (.s 3 3) (.s 1 3) (.n 12 (.s 5 7)
  (.n 13 (.s 6 7) (.s 1 12) (.g 13 13 3)) (.g 12 14 3))) (.g 14 14 1)) (.s 4 6) (.g 6 14 2))) (.s
  40 40) (.g 14 50 2)) (.s 4 40) (.g 14 14 2))) (.n 30 (.n 14 (.s 7 7) (.n 24 (.n 17 (.s 7 17) (.n
  54 (.s 24 30) (.s 14 40) (.n 6 (.s 6 24) (.n 19 (.s 5 19) (.n 11 (.n 9 (.s 9 11) (.s 9 10) (.g 9
  9 4)) (.s 6 11) (.g 11 11 4)) (.g 19 19 2)) (.g 2 4 6))) (.g 17 17 2)) (.s 10 14) (.g 4 4 2))
  (.g 4 14 4)) (.s 10 30) (.g 4 30 2))) (.n 17 (.n 3 (.s 3 17) (.s 3 7) (.n 30 (.n 22 (.s 5 17)
  (.n 13 (.s 13 17) (.n 29 (.n 23 (.n 24 (.s 5 24) (.n 28 (.s 5 23) (.n 21 (.n 47 (.s 17 30) (.s 7
  40) (.n 12 (.s 5 12) (.s 10 12) (.n 4 (.s 4 17) (.s 4 24) (.g 3 12 4)))) (.s 7 21) (.g 2 3 2))
  (.g 2 2 3)) (.g 2 24 3)) (.s 10 13) (.g 3 23 3)) (.s 7 22) (.g 2 3 3)) (.g 13 13 3)) (.g 3 3 2))
  (.s 10 30) (.g 3 3 3))) (.s 7 10) (.g 17 17 2)) (.n 30 (.n 25 (.s 5 20) (.n 60 (.s 30 30) (.n 65
  (.n 70 (.s 5 65) (.s 10 60) (.g 7 7 7)) (.s 25 40) (.g 2 7 7)) (.g 2 2 7)) (.g 2 7 2)) (.s 10
  30) (.g 7 7 2))

def tree10_85_62 : Tree :=
  .n 8 (.n 4 (.s 4 4) (.n 12 (.s 8 12) (.n 14 (.s 8 14) (.s 4 10) (.n 44 (.s 22 22) (.n 32 (.n 16
  (.s 8 8) (.s 4 12) (.n 34 (.n 24 (.s 8 24) (.s 12 12) (.n 54 (.s 20 34) (.s 10 44) (.g 14 24
  2))) (.s 10 34) (.g 2 16 2))) (.s 12 32) (.g 2 14 2)) (.g 14 14 2))) (.g 12 12 2)) (.g 4 4 4))
  (.n 4 (.n 16 (.s 4 16) (.s 8 8) (.n 18 (.s 4 18) (.s 8 10) (.n 3 (.n 1 (.s 1 3) (.n 6 (.s 3 3)
  (.n 12 (.n 34 (.s 12 22) (.n 7 (.s 3 4) (.s 1 6) (.n 17 (.s 3 17) (.s 17 17) (.g 7 17 2))) (.g 2
  16 2)) (.s 6 6) (.g 12 12 2)) (.g 6 18 2)) (.g 16 16 1)) (.n 6 (.n 12 (.s 6 6) (.n 11 (.s 11 11)
  (.s 3 8) (.n 24 (.s 4 20) (.s 12 12) (.n 42 (.s 20 22) (.n 34 (.n 52 (.n 38 (.s 4 34) (.n 48 (.s
  4 48) (.s 10 38) (.g 16 16 2)) (.g 11 11 2)) (.s 10 42) (.g 18 18 2)) (.s 8 34) (.g 2 16 2)) (.g
  2 24 2)))) (.g 12 12 2)) (.s 3 3) (.g 6 18 2)) (.n 42 (.s 20 22) (.n 21 (.n 1 (.s 1 20) (.n 43
  (.s 21 22) (.s 1 42) (.g 3 16 3)) (.g 16 16 1)) (.s 21 21) (.g 2 3 2)) (.g 2 16 3))))) (.s 4 4)
  (.g 4 4 4)) (.n 13 (.n 26 (.s 13 13) (.n 16 (.n 3 (.s 3 13) (.n 4 (.s 4 16) (.n 32 (.s 16 16)
  (.n 64 (.n 80 (.s 16 64) (.n 36 (.s 16 20) (.s 4 32) (.n 54 (.n 6 (.s 6 16) (.s 3 3) (.n 76 (.s
  22 54) (.s 4 76) (.g 6 6 8))) (.s 26 54) (.g 2 36 2))) (.g 8 8 8)) (.s 32 32) (.g 8 40 2)) (.g 8
  8 2)) (.g 4 4 4)) (.g 8 8 3)) (.s 10 16) (.g 8 16 2)) (.g 2 8 2)) (.n 3 (.n 26 (.n 4 (.s 4 22)
  (.n 6 (.s 3 3) (.s 4 6) (.n 52 (.s 26 26) (.n 56 (.n 28 (.s 28 28) (.n 78 (.s 22 56) (.n 18 (.n
  74 (.s 18 56) (.s 4 74) (.g 2 8 8)) (.s 10 18) (.g 6 18 2)) (.g 6 8 8)) (.g 6 6 2)) (.s 4 52)
  (.g 2 6 6)) (.g 2 2 6))) (.g 4 4 4)) (.s 13 13) (.g 2 8 2)) (.s 3 10) (.g 8 8 3)) (.n 42 (.s 20
  22) (.n 32 (.n 12 (.s 12 20) (.n 16 (.s 16 16) (.n 4 (.n 26 (.s 4 22) (.s 10 16) (.g 2 8 2)) (.s
  4 12) (.g 4 4 4)) (.g 8 16 2)) (.g 12 12 2)) (.s 10 32) (.g 8 8 2)) (.g 13 13 2)))

def tree10_85_63 : Tree :=
  .n 16 (.n 36 (.s 16 20) (.n 4 (.s 4 16) (.s 4 36) (.n 44 (.s 16 28) (.n 84 (.n 8 (.s 8 8) (.s 8
  36) (.n 32 (.s 16 16) (.n 68 (.s 16 68) (.s 32 36) (.g 2 2 8)) (.g 8 8 2))) (.s 40 44) (.g 2 2
  10)) (.g 2 10 4))) (.g 10 10 2)) (.s 16 40) (.n 48 (.s 20 28) (.n 8 (.s 8 20) (.s 8 40) (.n 80
  (.n 4 (.n 32 (.s 4 28) (.n 76 (.s 4 76) (.n 36 (.n 24 (.s 4 20) (.s 24 24) (.n 64 (.s 28 36) (.s
  32 32) (.g 24 24 2))) (.s 36 40) (.g 10 10 2)) (.g 2 10 8)) (.g 8 8 2)) (.n 36 (.n 52 (.s 28 52)
  (.s 4 48) (.n 18 (.s 18 18) (.n 74 (.n 6 (.s 6 74) (.n 34 (.n 42 (.n 70 (.s 28 42) (.n 76 (.s 34
  42) (.s 6 70) (.g 8 52 2)) (.g 2 52 2)) (.s 6 42) (.g 10 16 2)) (.s 6 34) (.g 2 16 2)) (.g 2 2
  6)) (.s 18 56) (.g 2 8 8)) (.g 18 18 2))) (.s 4 36) (.g 10 10 2)) (.n 24 (.n 52 (.s 24 28) (.n
  44 (.s 20 24) (.n 26 (.n 22 (.n 46 (.s 20 26) (.n 42 (.s 20 22) (.n 58 (.s 22 58) (.n 82 (.n 12
  (.s 12 12) (.s 12 40) (.n 6 (.s 6 20) (.s 6 40) (.n 1 (.n 21 (.s 1 20) (.s 21 21) (.n 41 (.s 41
  41) (.n 81 (.s 1 80) (.s 40 41) (.g 12 21 6)) (.g 4 21 2))) (.n 41 (.s 41 41) (.s 1 40) (.n 21
  (.n 59 (.s 21 59) (.s 1 58) (.g 2 41 2)) (.s 21 21) (.g 4 21 2))) (.g 1 1 1)))) (.s 40 42) (.g 2
  16 8)) (.g 10 16 4)) (.g 10 16 2)) (.g 4 10 4)) (.s 22 22) (.g 2 4 2)) (.s 26 26) (.g 2 8 2))
  (.g 2 10 4)) (.g 4 16 4)) (.s 24 24) (.g 4 4 2))) (.s 40 40) (.g 8 8 8))) (.g 16 16 2))

def tree10_85_64 : Tree :=
  .n 8 (.n 28 (.s 8 20) (.n 12 (.s 8 12) (.s 12 28) (.n 4 (.s 4 4) (.n 36 (.n 44 (.s 8 36) (.s 4
  40) (.n 14 (.n 6 (.s 6 8) (.n 3 (.n 5 (.s 3 5) (.n 1 (.n 34 (.s 14 20) (.s 6 28) (.n 9 (.s 1 8)
  (.s 4 5) (.g 9 9 2))) (.s 1 4) (.g 1 1 1)) (.g 2 2 5)) (.s 3 3) (.g 10 10 3)) (.g 2 6 6)) (.s 14
  14) (.g 14 14 2))) (.s 4 36) (.g 10 10 2)) (.g 12 12 4))) (.g 2 10 2)) (.n 12 (.n 6 (.s 6 6) (.n
  32 (.s 12 20) (.s 8 32) (.n 14 (.n 28 (.s 14 14) (.n 36 (.n 50 (.s 14 36) (.n 58 (.n 38 (.s 20
  38) (.n 30 (.n 34 (.s 14 20) (.s 6 28) (.n 16 (.s 14 16) (.s 8 8) (.g 2 16 2))) (.s 8 30) (.g 10
  30 2)) (.g 2 38 2)) (.s 8 50) (.g 10 32 2)) (.g 2 32 2)) (.s 8 28) (.g 10 10 2)) (.g 2 10 2))
  (.s 6 8) (.g 2 14 2))) (.g 2 6 6)) (.n 6 (.n 28 (.n 48 (.s 20 28) (.s 8 40) (.n 16 (.n 22 (.s 6
  16) (.n 4 (.s 4 16) (.s 4 4) (.n 14 (.s 6 14) (.s 8 14) (.g 2 14 4))) (.g 10 22 2)) (.s 8 8) (.g
  16 16 2))) (.s 12 28) (.g 2 10 2)) (.s 6 6) (.g 2 6 6)) (.n 4 (.n 16 (.s 4 16) (.s 8 8) (.n 48
  (.n 28 (.s 20 28) (.n 44 (.s 4 44) (.n 36 (.n 84 (.s 36 48) (.s 40 44) (.g 12 56 2)) (.s 8 28)
  (.g 10 10 2)) (.g 12 16 2)) (.g 2 10 2)) (.s 8 40) (.g 16 16 2))) (.s 4 4) (.g 12 12 4))) (.n 80
  (.n 6 (.n 74 (.s 6 74) (.n 34 (.n 28 (.s 6 28) (.n 68 (.s 34 34) (.s 28 40) (.g 2 2 8)) (.g 2 10
  2)) (.s 34 40) (.g 8 10 2)) (.g 2 56 2)) (.n 34 (.n 68 (.s 34 34) (.n 28 (.n 74 (.n 46 (.s 28
  46) (.s 6 40) (.n 62 (.s 28 34) (.s 6 62) (.n 3 (.n 23 (.s 3 20) (.n 17 (.s 3 17) (.s 6 17) (.n
  29 (.n 1 (.s 1 28) (.n 5 (.s 5 29) (.s 1 5) (.g 5 17 5)) (.g 1 1 1)) (.s 6 23) (.g 17 29 2)))
  (.g 23 23 2)) (.s 3 3) (.n 12 (.n 16 (.s 12 16) (.n 22 (.s 12 22) (.s 6 16) (.g 3 3 2)) (.g 16
  16 3)) (.s 6 6) (.g 10 12 3))))) (.s 6 68) (.g 2 56 2)) (.s 28 40) (.g 2 10 2)) (.g 2 2 8)) (.s
  6 34) (.g 8 10 2)) (.g 2 6 6)) (.s 40 40) (.g 8 56 2))

def tree10_85_65 : Tree :=
  .n 40 (.s 20 20) (.n 56 (.n 28 (.s 28 28) (.n 36 (.s 20 36) (.n 76 (.s 20 56) (.s 36 40) (.n 8
  (.n 4 (.s 4 4) (.s 4 36) (.n 12 (.s 8 12) (.s 12 28) (.n 48 (.s 8 48) (.n 24 (.n 32 (.s 8 24)
  (.n 64 (.s 8 56) (.s 28 36) (.n 16 (.s 8 8) (.s 16 16) (.g 16 16 4))) (.g 4 12 2)) (.s 24 24)
  (.g 4 4 2)) (.g 12 48 2)))) (.s 8 28) (.g 2 10 8))) (.g 10 10 2)) (.g 2 10 2)) (.n 28
  tree10_85_63 (.s 28 28) (.g 2 10 2)) tree10_85_64) (.n 8 (.n 4 (.s 4 4) (.n 12 (.s 8 12) (.n 28
  (.s 8 20) (.n 14 (.n 22 (.s 8 14) (.n 16 (.s 8 8) (.s 4 12) (.n 34 (.s 14 20) (.s 12 22) (.g 2
  16 2))) (.g 2 22 2)) (.s 14 14) (.g 10 14 2)) (.g 2 10 2)) (.g 12 12 2)) (.g 4 4 4)) (.n 4 (.n
  16 (.s 4 16) (.s 8 8) (.n 6 (.n 14 (.s 6 14) (.n 22 (.n 28 (.s 6 22) (.s 14 14) (.g 2 10 2)) (.s
  8 14) (.g 2 22 2)) (.g 10 14 2)) (.n 14 (.n 28 (.s 14 14) (.n 34 (.s 14 20) (.s 6 28) (.g 2 16
  2)) (.g 2 10 2)) (.s 6 8) (.g 10 14 2)) (.n 24 (.s 4 20) (.n 12 (.n 32 (.s 12 20) (.s 8 24) (.g
  6 10 2)) (.s 12 12) (.g 12 12 2)) (.g 2 6 2)))) (.s 4 4) (.g 4 4 4)) (.n 16 (.n 4 (.s 4 16) (.n
  32 (.s 16 16) (.n 36 (.s 16 20) (.s 4 32) (.g 10 10 2)) (.g 8 8 2)) (.g 4 4 4)) (.n 32 (.n 12
  (.s 12 20) (.n 4 (.n 28 (.s 4 28) (.s 12 16) (.g 2 10 2)) (.s 4 12) (.g 4 4 4)) (.g 12 12 2))
  (.s 16 16) (.g 8 8 2)) (.g 8 16 2)))

def tree10_85_66 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 7 (.n 47 (.s 7 40) (.s 3 47) (.n 1 (.s 1 6) (.n 4 (.s 4
  6) (.s 1 3) (.n 13 (.s 6 7) (.s 1 12) (.g 2 13 4))) (.g 1 30 2))) (.s 5 7) (.g 7 7 2)) (.g 2 12
  2)) (.g 3 3 3)) (.n 3 (.n 12 (.n 7 (.s 3 7) (.n 15 (.s 3 12) (.s 5 15) (.n 13 (.s 3 10) (.s 6 7)
  (.n 1 (.n 44 (.n 43 (.s 1 43) (.s 7 43) (.n 25 (.n 11 (.s 1 10) (.s 5 6) (.n 45 (.s 1 44) (.s 5
  45) (.n 4 (.s 1 3) (.n 16 (.n 26 (.s 1 25) (.s 6 20) (.n 8 (.s 8 8) (.s 4 4) (.g 2 8 2))) (.s 4
  16) (.g 11 16 2)) (.g 2 11 4)))) (.s 5 20) (.g 2 25 2))) (.s 6 44) (.g 13 15 2)) (.s 1 5) (.g 1
  13 2)))) (.g 7 7 2)) (.s 6 6) (.g 2 12 2)) (.s 3 3) (.g 3 3 3)) (.n 80 (.s 40 40) (.n 60 (.n 70
  (.s 10 60) (.s 20 50) (.n 3 (.n 7 (.s 3 7) (.n 12 (.n 27 (.n 24 (.s 3 24) (.n 48 (.s 12 48) (.s
  24 24) (.g 2 30 2)) (.g 2 6 2)) (.s 7 20) (.g 27 27 2)) (.s 5 7) (.g 2 12 2)) (.g 7 7 2)) (.n 8
  (.n 16 (.s 8 8) (.n 48 (.s 8 40) (.n 11 (.n 24 (.n 12 (.s 12 12) (.n 4 (.s 4 4) (.s 4 12) (.n 19
  (.s 8 11) (.s 3 16) (.g 19 19 4))) (.g 2 12 2)) (.s 24 24) (.g 2 6 2)) (.s 5 11) (.g 11 11 6))
  (.g 2 30 2)) (.g 6 16 6)) (.s 3 5) (.g 6 8 2)) (.g 3 3 3))) (.s 20 60) (.g 6 6 6)) (.g 2 30 6))

def tree10_85_67 : Tree :=
  .n 7 (.n 17 (.s 7 10) (.n 3 (.s 3 7) (.s 3 17) (.n 22 (.n 29 (.s 7 22) (.n 24 (.n 31 (.s 7 24)
  (.n 12 (.s 10 12) (.s 5 12) (.n 14 (.s 7 7) (.s 14 17) (.g 12 14 3))) (.g 3 31 2)) (.s 5 24) (.g
  2 24 3)) (.g 2 3 3)) (.s 5 17) (.g 3 3 2))) (.g 17 17 2)) (.n 4 (.n 14 (.s 4 10) (.s 7 7) (.n 44
  (.s 4 40) (.n 80 (.s 40 40) (.n 36 (.s 4 36) (.s 36 44) (.n 6 (.s 4 6) (.n 1 (.n 3 (.s 1 3) (.s
  3 3) (.n 12 (.n 13 (.s 1 12) (.s 6 7) (.g 13 13 3)) (.s 5 7) (.g 12 14 3))) (.s 1 5) (.g 14 14
  1)) (.g 6 14 2))) (.g 14 50 2)) (.g 14 14 2))) (.n 1 (.n 9 (.s 1 9) (.s 4 5) (.n 27 (.n 17 (.s
  10 17) (.n 34 (.n 68 (.s 34 34) (.n 75 (.n 11 (.s 1 10) (.s 4 7) (.n 85 (.s 10 75) (.s 17 68)
  (.g 2 11 9))) (.s 7 68) (.g 9 50 2)) (.g 2 50 2)) (.s 17 17) (.g 9 9 2)) (.g 17 17 2)) (.s 7 20)
  (.g 2 9 2))) (.s 1 4) (.n 11 (.n 12 (.n 6 (.s 6 6) (.n 24 (.s 12 12) (.s 4 20) (.n 3 (.n 8 (.s 3
  8) (.s 4 4) (.g 8 8 1)) (.s 3 3) (.g 2 24 3))) (.g 1 1 6)) (.s 5 7) (.g 2 2 1)) (.s 4 7) (.g 1 2
  1))) (.n 14 (.n 30 (.s 10 30) (.n 24 (.s 10 14) (.n 17 (.n 54 (.s 14 40) (.s 24 30) (.n 6 (.n 19
  (.n 11 (.s 6 11) (.n 9 (.s 9 10) (.s 9 11) (.g 9 9 4)) (.g 11 11 4)) (.s 5 19) (.g 19 19 2)) (.s
  6 24) (.g 2 4 6))) (.s 7 17) (.g 17 17 2)) (.g 4 4 2)) (.g 4 30 2)) (.s 7 7) (.g 4 14 4))) (.n
  25 (.n 65 (.s 25 40) (.n 60 (.n 70 (.s 10 60) (.s 5 65) (.g 7 7 7)) (.s 5 60) (.g 2 2 7)) (.g 2
  7 7)) (.s 5 20) (.g 2 7 2))

def tree10_85_68 : Tree :=
  .n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4 16) (.n 18 (.s 8 10) (.s 4 18) (.n 3 (.n 6 (.s 3 3)
  (.n 12 (.n 11 (.s 3 8) (.s 11 11) (.n 24 (.s 12 12) (.s 4 20) (.n 42 (.n 34 (.s 8 34) (.n 52 (.s
  10 42) (.n 38 (.n 48 (.s 10 38) (.s 4 48) (.g 16 16 2)) (.s 4 34) (.g 11 11 2)) (.g 18 18 2))
  (.g 2 16 2)) (.s 20 22) (.g 2 24 2)))) (.s 6 6) (.g 12 12 2)) (.g 6 18 2)) (.n 1 (.n 6 (.n 12
  (.s 6 6) (.n 34 (.n 7 (.s 1 6) (.s 3 4) (.n 17 (.s 17 17) (.s 3 17) (.g 7 17 2))) (.s 12 22) (.g
  2 16 2)) (.g 12 12 2)) (.s 3 3) (.g 6 18 2)) (.s 1 3) (.g 16 16 1)) (.n 42 (.n 21 (.s 21 21) (.n
  1 (.n 43 (.s 1 42) (.s 21 22) (.g 3 16 3)) (.s 1 20) (.g 16 16 1)) (.g 2 3 2)) (.s 20 22) (.g 2
  16 3))))) (.g 4 4 4)) (.n 4 (.n 12 (.n 14 (.s 4 10) (.s 8 14) (.n 44 (.n 32 (.s 12 32) (.n 16
  (.s 4 12) (.s 8 8) (.n 34 (.s 10 34) (.n 24 (.s 12 12) (.s 8 24) (.n 54 (.s 10 44) (.s 20 34)
  (.g 14 24 2))) (.g 2 16 2))) (.g 2 14 2)) (.s 22 22) (.g 14 14 2))) (.s 8 12) (.g 12 12 2)) (.s
  4 4) (.g 4 4 4)) (.n 13 (.n 3 (.s 3 10) (.n 26 (.s 13 13) (.n 4 (.n 6 (.s 4 6) (.s 3 3) (.n 52
  (.n 56 (.s 4 52) (.n 28 (.n 78 (.n 18 (.s 10 18) (.n 74 (.s 4 74) (.s 18 56) (.g 2 8 8)) (.g 6
  18 2)) (.s 22 56) (.g 6 8 8)) (.s 28 28) (.g 6 6 2)) (.g 2 6 6)) (.s 26 26) (.g 2 2 6))) (.s 4
  22) (.g 4 4 4)) (.g 2 8 2)) (.g 8 8 3)) (.n 26 (.n 16 (.s 10 16) (.n 3 (.n 4 (.n 32 (.n 64 (.s
  32 32) (.n 80 (.n 36 (.s 4 32) (.s 16 20) (.n 54 (.s 26 54) (.n 6 (.s 3 3) (.s 6 16) (.n 76 (.s
  4 76) (.s 22 54) (.g 6 6 8))) (.g 2 36 2))) (.s 16 64) (.g 8 8 8)) (.g 8 40 2)) (.s 16 16) (.g 8
  8 2)) (.s 4 16) (.g 4 4 4)) (.s 3 13) (.g 8 8 3)) (.g 8 16 2)) (.s 13 13) (.g 2 8 2)) (.n 42 (.n
  32 (.s 10 32) (.n 12 (.n 16 (.n 4 (.s 4 12) (.n 26 (.s 10 16) (.s 4 22) (.g 2 8 2)) (.g 4 4 4))
  (.s 16 16) (.g 8 16 2)) (.s 12 20) (.g 12 12 2)) (.g 8 8 2)) (.s 20 22) (.g 13 13 2)))

def tree10_85_69 : Tree :=
  .n 16 (.s 16 40) (.n 36 (.n 4 (.s 4 36) (.s 4 16) (.n 44 (.n 84 (.s 40 44) (.n 8 (.s 8 36) (.s 8
  8) (.n 32 (.n 68 (.s 32 36) (.s 16 68) (.g 2 2 8)) (.s 16 16) (.g 8 8 2))) (.g 2 2 10)) (.s 16
  28) (.g 2 10 4))) (.s 16 20) (.g 10 10 2)) (.n 48 (.n 8 (.s 8 40) (.s 8 20) (.n 80 (.s 40 40)
  (.n 4 (.n 36 (.s 4 36) (.n 52 (.s 4 48) (.s 28 52) (.n 18 (.n 74 (.s 18 56) (.n 6 (.n 34 (.s 6
  34) (.n 42 (.s 6 42) (.n 70 (.n 76 (.s 6 70) (.s 34 42) (.g 8 52 2)) (.s 28 42) (.g 2 52 2)) (.g
  10 16 2)) (.g 2 16 2)) (.s 6 74) (.g 2 2 6)) (.g 2 8 8)) (.s 18 18) (.g 18 18 2))) (.g 10 10 2))
  (.n 32 (.n 76 (.n 36 (.s 36 40) (.n 24 (.s 24 24) (.s 4 20) (.n 64 (.s 32 32) (.s 28 36) (.g 24
  24 2))) (.g 10 10 2)) (.s 4 76) (.g 2 10 8)) (.s 4 28) (.g 8 8 2)) (.n 52 (.n 24 (.s 24 24) (.n
  26 (.s 26 26) (.n 44 (.n 46 (.n 22 (.s 22 22) (.n 42 (.n 58 (.n 82 (.s 40 42) (.n 12 (.s 12 40)
  (.s 12 12) (.n 6 (.s 6 40) (.s 6 20) (.n 1 (.n 41 (.s 1 40) (.s 41 41) (.n 21 (.s 21 21) (.n 59
  (.s 1 58) (.s 21 59) (.g 2 41 2)) (.g 4 21 2))) (.n 21 (.s 21 21) (.s 1 20) (.n 41 (.n 81 (.s 40
  41) (.s 1 80) (.g 12 21 6)) (.s 41 41) (.g 4 21 2))) (.g 1 1 1)))) (.g 2 16 8)) (.s 22 58) (.g
  10 16 4)) (.s 20 22) (.g 10 16 2)) (.g 2 4 2)) (.s 20 26) (.g 4 10 4)) (.s 20 24) (.g 2 10 4))
  (.g 2 8 2)) (.g 4 4 2)) (.s 28 52) (.g 4 16 4))) (.g 8 8 8))) (.s 20 28) (.g 16 16 2))

def tree10_85_70 : Tree :=
  .n 8 (.n 12 (.n 6 (.s 6 6) (.n 28 (.s 12 28) (.n 48 (.s 8 40) (.s 20 28) (.n 22 (.n 16 (.s 8 8)
  (.n 14 (.s 8 14) (.s 6 14) (.n 4 (.s 4 4) (.s 4 16) (.g 2 14 4))) (.g 16 16 2)) (.s 6 22) (.g 10
  22 2))) (.g 2 10 2)) (.g 2 6 6)) (.n 6 (.n 32 (.s 8 32) (.s 12 20) (.n 14 (.s 6 8) (.n 28 (.n 36
  (.s 8 28) (.n 50 (.n 58 (.s 8 50) (.n 38 (.n 30 (.s 8 30) (.n 34 (.s 6 28) (.s 14 20) (.n 16 (.s
  8 8) (.s 14 16) (.g 2 16 2))) (.g 10 30 2)) (.s 20 38) (.g 2 38 2)) (.g 10 32 2)) (.s 14 36) (.g
  2 32 2)) (.g 10 10 2)) (.s 14 14) (.g 2 10 2)) (.g 2 14 2))) (.s 6 6) (.g 2 6 6)) (.n 4 (.s 4 4)
  (.n 16 (.s 8 8) (.s 4 16) (.n 48 (.s 8 40) (.n 28 (.n 44 (.n 36 (.s 8 28) (.n 84 (.s 40 44) (.s
  36 48) (.g 12 56 2)) (.g 10 10 2)) (.s 4 44) (.g 12 16 2)) (.s 20 28) (.g 2 10 2)) (.g 16 16
  2))) (.g 12 12 4))) (.n 28 (.n 12 (.s 12 28) (.s 8 12) (.n 4 (.n 36 (.s 4 36) (.n 44 (.s 4 40)
  (.s 8 36) (.n 18 (.n 14 (.s 4 14) (.n 6 (.n 3 (.s 3 3) (.n 5 (.n 1 (.s 1 4) (.n 34 (.s 6 28) (.s
  14 20) (.n 9 (.s 4 5) (.s 1 8) (.g 9 9 2))) (.g 1 1 1)) (.s 3 5) (.g 2 2 5)) (.g 10 10 3)) (.s 6
  8) (.g 2 6 6)) (.g 14 14 2)) (.s 18 18) (.g 10 18 2))) (.g 10 10 2)) (.s 4 4) (.g 12 12 4))) (.s
  8 20) (.g 2 10 2)) (.n 80 (.s 40 40) (.n 6 (.n 34 (.s 6 34) (.n 68 (.n 28 (.s 28 40) (.n 74 (.s
  6 68) (.n 46 (.s 6 40) (.s 28 46) (.n 62 (.s 6 62) (.s 28 34) (.n 3 (.s 3 3) (.n 23 (.n 17 (.s 6
  17) (.s 3 17) (.n 83 (.n 15 (.s 15 68) (.n 43 (.s 40 43) (.s 15 28) (.g 10 17 2)) (.g 15 15 2))
  (.s 3 80) (.g 2 17 8))) (.s 3 20) (.g 23 23 2)) (.n 14 (.n 37 (.n 23 (.s 14 23) (.n 43 (.s 6 37)
  (.s 20 23) (.g 3 43 2)) (.g 23 23 2)) (.s 37 37) (.g 3 37 2)) (.s 14 14) (.g 8 14 3))))) (.g 2
  56 2)) (.g 2 10 2)) (.s 34 34) (.g 2 2 8)) (.g 8 10 2)) (.n 74 (.n 34 (.s 34 40) (.n 28 (.n 68
  (.s 28 40) (.s 34 34) (.g 2 2 8)) (.s 6 28) (.g 2 10 2)) (.g 8 10 2)) (.s 6 74) (.g 2 56 2)) (.g
  2 6 6)) (.g 8 56 2))

def tree10_85_71 : Tree :=
  .n 40 (.n 56 (.n 28 (.s 28 28) tree10_85_69 (.g 2 10 2)) (.n 28 (.n 36 (.n 76 (.s 36 40) (.s 20
  56) (.n 8 (.s 8 28) (.n 4 (.s 4 36) (.s 4 4) (.n 12 (.s 12 28) (.s 8 12) (.n 48 (.n 24 (.s 24
  24) (.n 32 (.n 64 (.s 28 36) (.s 8 56) (.n 16 (.s 16 16) (.s 8 8) (.g 16 16 4))) (.s 8 24) (.g 4
  12 2)) (.g 4 4 2)) (.s 8 48) (.g 12 48 2)))) (.g 2 10 8))) (.s 20 36) (.g 10 10 2)) (.s 28 28)
  (.g 2 10 2)) tree10_85_70) (.s 20 20) (.n 8 (.n 4 (.s 4 4) (.n 16 (.s 8 8) (.s 4 16) (.n 6 (.n
  14 (.s 6 8) (.n 28 (.n 34 (.s 6 28) (.s 14 20) (.g 2 16 2)) (.s 14 14) (.g 2 10 2)) (.g 10 14
  2)) (.n 14 (.n 22 (.s 8 14) (.n 28 (.s 14 14) (.s 6 22) (.g 2 10 2)) (.g 2 22 2)) (.s 6 14) (.g
  10 14 2)) (.n 24 (.n 12 (.s 12 12) (.n 32 (.s 8 24) (.s 12 20) (.g 6 10 2)) (.g 12 12 2)) (.s 4
  20) (.g 2 6 2)))) (.g 4 4 4)) (.n 4 (.n 12 (.n 28 (.n 14 (.s 14 14) (.n 22 (.n 16 (.s 4 12) (.s
  8 8) (.n 34 (.s 12 22) (.s 14 20) (.g 2 16 2))) (.s 8 14) (.g 2 22 2)) (.g 10 14 2)) (.s 8 20)
  (.g 2 10 2)) (.s 8 12) (.g 12 12 2)) (.s 4 4) (.g 4 4 4)) (.n 16 (.n 32 (.s 16 16) (.n 12 (.n 4
  (.s 4 12) (.n 28 (.s 12 16) (.s 4 28) (.g 2 10 2)) (.g 4 4 4)) (.s 12 20) (.g 12 12 2)) (.g 8 8
  2)) (.n 4 (.n 32 (.n 36 (.s 4 32) (.s 16 20) (.g 10 10 2)) (.s 16 16) (.g 8 8 2)) (.s 4 16) (.g
  4 4 4)) (.g 8 16 2)))

def tree10_85_72 : Tree :=
  .n 20 (.n 10 (.s 10 10) (.n 40 (.s 20 20) (.n 5 (.n 50 (.n 30 (.s 20 30) (.s 10 30)
  tree10_85_60) (.s 10 40) tree10_85_61) (.s 5 5) (.n 50 (.n 30 (.s 20 30) (.s 10 30) (.n 3 (.n 23
  (.s 3 20) (.n 47 (.s 3 47) (.n 7 (.n 17 (.s 3 17) (.s 17 23) (.n 63 (.n 70 (.s 7 63) (.s 23 47)
  (.n 13 (.s 7 13) (.s 10 13) (.g 13 17 5))) (.s 23 40) (.g 17 30 2))) (.s 7 40) (.g 7 7 2)) (.g 2
  5 5)) (.g 2 5 2)) (.n 7 (.n 13 (.s 7 13) (.s 3 10) (.n 43 (.s 7 43) (.s 3 40) (.n 14 (.s 7 7)
  (.n 25 (.s 25 25) (.n 26 (.n 22 (.n 48 (.s 22 26) (.n 51 (.n 58 (.s 7 51) (.s 10 48) (.g 5 13
  5)) (.s 3 48) (.g 5 30 2)) (.g 2 30 2)) (.s 3 22) (.g 5 22 2)) (.s 14 26) (.g 5 5 2)) (.g 2 25
  2)) (.g 13 14 2)))) (.s 3 7) (.g 7 7 2)) (.g 3 3 3))) (.s 10 40) (.g 5 5 5))) (.n 22
  tree10_85_62 (.n 12 (.n 32 (.s 12 20) (.s 10 22) (.n 8 (.s 8 12) (.n 4 (.n 14 (.n 16 (.s 4 12)
  (.s 8 8) (.n 34 (.s 14 20) (.n 24 (.s 4 20) (.s 10 24) (.n 42 (.n 56 (.s 14 42) (.s 22 34) (.g
  16 24 2)) (.s 8 34) (.g 2 24 2))) (.g 2 16 2))) (.s 8 14) (.g 2 14 2)) (.s 4 4) (.g 4 4 4)) (.g
  8 8 2))) (.s 10 12) (.g 12 12 2)) (.g 2 22 2))) tree10_85_65) (.n 10 (.n 40 (.n 5 (.s 5 5) (.n
  50 (.s 10 40) (.n 30 (.s 10 30) (.s 20 30) tree10_85_66) tree10_85_67) (.n 50 (.s 10 40) (.n 30
  (.s 10 30) (.s 20 30) (.n 3 (.n 7 (.s 3 7) (.n 13 (.s 3 10) (.s 7 13) (.n 43 (.s 3 40) (.s 7 43)
  (.n 14 (.n 25 (.n 26 (.s 14 26) (.n 22 (.s 3 22) (.n 48 (.n 51 (.s 3 48) (.n 58 (.s 10 48) (.s 7
  51) (.g 5 13 5)) (.g 5 30 2)) (.s 22 26) (.g 2 30 2)) (.g 5 22 2)) (.g 5 5 2)) (.s 25 25) (.g 2
  25 2)) (.s 7 7) (.g 13 14 2)))) (.g 7 7 2)) (.n 23 (.n 47 (.n 7 (.s 7 40) (.n 17 (.s 17 23) (.s
  3 17) (.n 63 (.s 23 40) (.n 70 (.s 23 47) (.s 7 63) (.n 13 (.s 10 13) (.s 7 13) (.g 13 17 5)))
  (.g 17 30 2))) (.g 7 7 2)) (.s 3 47) (.g 2 5 5)) (.s 3 20) (.g 2 5 2)) (.g 3 3 3))) (.g 5 5 5)))
  (.s 20 20) (.n 22 (.n 12 (.s 10 12) (.n 32 (.s 10 22) (.s 12 20) (.n 8 (.n 4 (.s 4 4) (.n 14 (.s
  8 14) (.n 16 (.s 8 8) (.s 4 12) (.n 34 (.n 24 (.s 10 24) (.s 4 20) (.n 42 (.s 8 34) (.n 56 (.s
  22 34) (.s 14 42) (.g 16 24 2)) (.g 2 24 2))) (.s 14 20) (.g 2 16 2))) (.g 2 14 2)) (.g 4 4 4))
  (.s 8 12) (.g 8 8 2))) (.g 12 12 2)) tree10_85_68 (.g 2 22 2))) (.s 10 10) tree10_85_71) (.g 2 2
  2)

def tree10_85_73 : Tree :=
  .n 2 (.n 4 (.s 2 2) (.n 8 (.n 1 (.s 1 1) (.n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) tree10_85_0)
  (.n 5 tree10_85_2 (.s 1 4) tree10_85_7)) (.n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) (.n 20 (.n 5
  (.n 15 (.s 5 15) (.n 25 (.s 5 20) (.s 10 15) (.n 11 (.n 16 (.s 5 11) (.n 19 (.s 8 11) (.s 4 15)
  (.n 28 (.s 8 20) (.n 12 (.s 8 12) (.s 4 12) (.n 26 (.n 32 (.n 3 (.s 2 3) (.n 46 (.s 20 26) (.n
  52 (.s 20 32) (.n 50 (.n 55 (.s 5 50) (.s 3 52) (.g 1 6 6)) (.s 4 46) (.g 1 1 6)) (.g 19 25 1))
  (.g 19 19 1)) (.g 1 3 1)) (.s 4 28) (.g 12 12 1)) (.s 10 16) (.g 6 12 1))) (.g 1 19 1))) (.g 1
  16 1)) (.s 4 11) (.g 6 11 1))) (.g 1 6 1)) (.s 5 5) (.n 14 (.n 18 (.s 2 18) (.n 22 (.s 2 20) (.s
  4 18) (.n 36 (.n 50 (.s 14 36) (.n 46 (.n 54 (.s 8 46) (.s 4 50) (.g 1 5 6)) (.s 4 46) (.g 1 5
  5)) (.g 5 5 5)) (.s 18 18) (.g 6 22 1))) (.g 5 5 1)) (.s 4 10) (.g 1 5 1))) (.s 10 10) (.g 6 6
  1))) (.g 1 1 1))) (.s 4 4) (.n 1 (.s 1 1) tree10_85_9 tree10_85_10)) (.n 40 (.n 1 (.s 1 1) (.n
  20 (.s 20 20) (.n 19 (.n 21 (.s 2 19) (.s 1 20) tree10_85_12) (.s 1 19) tree10_85_14)
  tree10_85_21) tree10_85_22) (.n 1 (.s 1 1) tree10_85_28 tree10_85_29) (.g 4 4 4))) (.n 4 (.n 8
  (.s 4 4) (.n 1 (.n 10 (.n 6 (.s 4 6) (.s 2 6) tree10_85_30) (.s 2 8) (.n 5 (.s 1 4) tree10_85_32
  tree10_85_37)) (.s 1 1) (.n 10 (.n 6 (.s 4 6) (.s 2 6) (.n 20 (.s 10 10) (.n 5 (.s 5 5) (.n 15
  (.n 25 (.s 10 15) (.s 5 20) (.n 16 (.n 12 (.s 4 12) (.s 8 12) (.n 3 (.n 26 (.s 10 16) (.n 32 (.s
  16 16) (.n 34 (.n 58 (.n 50 (.s 16 34) (.n 55 (.s 3 55) (.s 5 50) (.g 1 6 6)) (.g 1 1 6)) (.s 26
  32) (.g 25 25 1)) (.s 2 32) (.g 1 25 1)) (.g 12 12 1)) (.g 6 12 1)) (.s 2 3) (.g 1 3 1))) (.s 8
  8) (.g 1 16 1))) (.s 5 15) (.g 1 6 1)) (.n 18 (.n 14 (.s 4 10) (.n 22 (.s 4 18) (.s 2 20) (.n 36
  (.s 18 18) (.n 50 (.n 46 (.s 4 46) (.n 54 (.s 4 50) (.s 8 46) (.g 1 5 6)) (.g 1 5 5)) (.s 14 36)
  (.g 5 5 5)) (.g 6 22 1))) (.g 1 5 1)) (.s 2 18) (.g 5 5 1))) (.g 6 6 1))) (.s 2 8) (.g 1 1 1)))
  (.n 1 tree10_85_39 (.s 1 1) tree10_85_40)) (.s 2 2) (.n 40 (.n 1 tree10_85_46 (.s 1 1)
  tree10_85_47) (.n 1 (.n 20 (.n 19 (.s 1 19) (.n 21 (.s 1 20) (.s 2 19) tree10_85_49)
  tree10_85_51) (.s 20 20) tree10_85_58) (.s 1 1) tree10_85_59) (.g 4 4 4))) tree10_85_72

def tree10_85 : Tree :=
  tree10_85_73

def tree11_93_0 : Tree :=
  .n 64 (.n 66 (.s 2 64) (.n 56 (.s 8 56) (.s 10 56) (.n 5 (.n 1 (.s 1 1) (.n 62 (.s 2 62) (.s 4
  62) (.n 3 (.s 2 3) (.s 1 3) (.n 32 (.s 32 32) (.n 16 (.s 8 8) (.s 16 16) (.n 13 (.s 5 8) (.n 59
  (.s 5 59) (.n 23 (.n 46 (.s 23 23) (.s 13 46) (.g 3 16 3)) (.s 10 13) (.g 6 23 3)) (.g 16 16 3))
  (.g 13 16 3))) (.g 3 32 3)))) (.g 1 1 6)) (.s 5 5) (.g 5 6 5))) (.g 6 6 6)) (.s 10 64) (.n 5 (.n
  3 (.s 2 3) (.n 1 (.s 1 1) (.s 1 3) (.n 7 (.s 2 5) (.s 3 4) (.n 70 (.n 62 (.s 8 62) (.n 65 (.s 5
  65) (.s 3 62) (.g 1 1 7)) (.g 1 7 6)) (.s 4 70) (.g 1 6 7)))) (.n 7 (.s 2 5) (.n 12 (.n 17 (.s 5
  12) (.s 7 10) (.n 20 (.s 8 12) (.s 10 10) (.g 17 20 3))) (.n 16 (.s 8 8) (.s 4 12) (.n 86 (.n 1
  (.s 1 1) (.n 73 (.n 78 (.s 5 73) (.s 4 74) (.n 81 (.s 5 81) (.s 7 74) (.n 24 (.n 48 (.s 24 24)
  (.n 49 (.s 24 49) (.s 1 48) (.g 6 16 3)) (.g 3 48 3)) (.s 12 12) (.g 3 24 6)))) (.s 1 73) (.g 3
  16 6)) (.g 1 6 1)) (.s 12 74) (.g 16 16 6))) (.n 78 (.n 39 (.s 39 39) (.n 70 (.s 8 70) (.s 4 70)
  (.n 37 (.n 29 (.s 8 29) (.s 10 29) (.n 1 (.s 1 1) (.n 86 (.s 8 78) (.n 85 (.n 32 (.s 5 32) (.s 7
  32) (.n 11 (.n 9 (.s 2 9) (.s 1 9) (.n 87 (.s 2 85) (.s 1 86) (.g 3 3 9))) (.s 1 10) (.g 11 32
  3))) (.s 1 85) (.g 29 29 3)) (.g 3 29 6)) (.g 1 1 3))) (.s 37 37) (.g 6 37 3))) (.g 6 6 3)) (.s
  4 74) (.g 12 12 6))) (.g 3 7 6))) (.s 5 5) (.g 5 5 6))

def tree11_93_1 : Tree :=
  .n 64 (.n 66 (.s 2 64) (.n 56 (.s 8 56) (.s 10 56) (.n 5 (.n 1 (.s 1 1) (.n 62 (.s 2 62) (.s 4
  62) (.n 3 (.s 2 3) (.s 1 3) (.n 32 (.s 32 32) (.n 36 (.n 9 (.s 5 9) (.s 1 9) (.n 38 (.s 2 36)
  (.n 16 (.s 2 14) (.s 16 16) (.n 19 (.s 5 14) (.s 19 19) (.g 16 19 3))) (.g 9 38 3))) (.s 4 32)
  (.g 3 6 3)) (.g 3 32 3)))) (.g 1 1 6)) (.s 5 5) (.g 5 6 5))) (.g 6 6 6)) (.n 3 (.n 5 (.s 2 3)
  (.s 5 5) (.n 7 (.s 7 7) (.n 57 (.n 55 (.s 2 55) (.n 65 (.s 8 57) (.s 10 55) (.g 5 6 6)) (.g 5 5
  5)) (.s 7 57) (.g 6 6 5)) (.g 5 6 7))) (.n 1 (.s 1 1) (.s 1 3) (.n 16 (.s 2 14) (.n 19 (.n 11
  (.s 8 11) (.n 21 (.s 2 19) (.s 10 11) (.g 6 6 1)) (.g 1 1 1)) (.s 3 16) (.g 1 19 6)) (.g 1 6
  1))) (.n 60 (.n 68 (.s 8 60) (.s 4 64) (.n 7 (.s 7 7) (.n 11 (.n 71 (.s 11 60) (.s 7 64) (.n 22
  (.s 8 14) (.n 44 (.n 12 (.s 2 12) (.s 10 12) (.n 42 (.s 2 42) (.s 22 42) (.g 3 12 3))) (.s 22
  22) (.g 3 44 3)) (.g 22 22 3))) (.s 4 7) (.g 3 11 6)) (.g 7 7 6))) (.s 4 60) (.g 3 3 6))) (.n 5
  (.n 1 (.s 1 1) (.n 3 (.s 2 3) (.s 1 3) (.n 7 (.s 2 5) (.n 17 (.n 34 (.s 17 17) (.n 41 (.n 33 (.s
  8 33) (.s 1 33) (.g 3 3 3)) (.s 7 34) (.g 6 41 3)) (.g 3 34 3)) (.s 7 10) (.g 3 17 6)) (.g 3 7
  6))) (.g 1 64 1)) (.s 5 5) (.g 5 5 6))

def tree11_93_2 : Tree :=
  .n 41 (.n 33 (.s 8 33) (.n 39 (.s 2 39) (.s 6 33) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s 2 11) (.s 4
  9) (.n 1 (.s 1 1) (.n 43 (.s 2 41) (.n 47 (.n 7 (.s 2 5) (.s 1 6) (.n 44 (.n 49 (.s 2 47) (.s 6
  43) (.n 12 (.n 19 (.s 8 11) (.n 53 (.s 12 41) (.n 52 (.s 5 47) (.s 1 52) (.n 82 (.s 41 41) (.n
  83 (.n 42 (.s 2 42) (.s 1 42) (.n 72 (.s 11 72) (.s 19 53) (.g 3 42 3))) (.s 1 82) (.g 7 49 3))
  (.g 3 52 3))) (.g 13 13 3)) (.g 3 19 3)) (.s 6 6) (.g 10 12 3))) (.s 1 43) (.g 7 10 3))) (.s 4
  43) (.g 10 10 3)) (.g 3 13 3)) (.g 1 3 1))) (.g 3 9 3)) (.n 7 (.s 2 5) (.s 4 7) (.n 37 (.n 44
  (.n 29 (.s 8 29) (.s 4 29) (.n 85 (.s 41 44) (.n 22 (.s 22 22) (.s 11 11) (.n 52 (.s 8 44) (.s
  33 52) (.g 3 22 3))) (.g 29 29 3))) (.s 11 33) (.g 7 10 3)) (.s 4 33) (.g 3 7 3))) (.n 1 (.s 1
  1) (.n 49 (.s 8 41) (.n 7 (.s 2 5) (.s 1 6) (.n 37 (.n 45 (.s 8 37) (.s 4 45) (.g 7 11 3)) (.s 4
  33) (.g 3 7 3))) (.g 11 11 3)) (.g 1 1 1)))) (.g 3 3 3)) (.n 47 (.n 45 (.s 2 45) (.s 4 41) (.n
  82 (.n 35 (.s 35 47) (.s 6 35) (.n 1 (.s 1 1) (.n 40 (.n 7 (.s 2 5) (.s 1 6) (.n 37 (.n 77 (.s 5
  77) (.n 80 (.s 2 80) (.n 73 (.n 76 (.n 9 (.s 9 73) (.n 33 (.s 33 40) (.n 15 (.n 39 (.s 2 37) (.s
  6 33) (.n 84 (.s 2 82) (.s 4 80) (.n 18 (.n 22 (.s 15 22) (.n 78 (.s 2 76) (.s 1 77) (.n 16 (.s
  2 16) (.s 6 16) (.g 16 35 3))) (.g 22 35 3)) (.s 9 9) (.g 18 39 3)))) (.s 6 9) (.g 3 15 3)) (.g
  3 3 3)) (.g 9 9 3)) (.s 1 76) (.g 3 10 7)) (.s 4 73) (.g 3 7 7)) (.g 7 10 7)) (.g 7 7 7)) (.s 4
  37) (.g 3 7 3))) (.s 1 40) (.g 3 10 3)) (.g 1 35 1))) (.s 41 41) (.g 10 45 3))) (.s 6 41) (.g 10
  10 3)) (.n 7 (.s 2 5) (.n 11 (.n 1 (.s 1 1) (.s 1 6) (.n 13 (.s 2 11) (.s 6 7) (.g 1 3 1))) (.s
  4 7) (.g 3 11 3)) (.g 7 7 3))

def tree11_93_3 : Tree :=
  .n 41 (.n 28 (.s 13 28) (.s 14 14) (.n 78 (.n 88 (.n 37 (.s 37 41) (.s 16 21) (.n 3 (.n 91 (.s 3
  88) (.s 14 77) (.n 18 (.n 9 (.s 9 9) (.n 23 (.s 18 23) (.s 9 14) (.g 23 23 5)) (.g 9 37 5)) (.s
  4 14) (.g 18 28 5))) (.s 1 3) (.g 5 5 3))) (.s 11 77) (.g 15 28 5)) (.s 1 77) (.g 5 28 5))) (.n
  55 (.n 82 (.s 13 69) (.s 41 41) (.n 22 (.n 32 (.n 57 (.s 2 55) (.s 16 41) (.n 7 (.n 63 (.s 8 55)
  (.s 14 63) (.n 9 (.s 2 7) (.n 91 (.s 22 69) (.s 14 77) (.n 23 (.s 23 32) (.s 9 14) (.g 23 23
  5))) (.g 9 9 5))) (.s 1 6) (.g 5 7 5))) (.s 11 21) (.g 5 32 5)) (.s 1 21) (.g 15 22 5))) (.s 14
  41) (.g 5 5 5)) (.n 3 (.n 91 (.n 22 (.s 22 69) (.s 1 21) (.n 72 (.s 3 69) (.n 82 (.s 13 69) (.n
  89 (.s 2 89) (.n 75 (.n 78 (.s 3 75) (.s 1 77) (.n 7 (.n 18 (.n 28 (.n 83 (.s 8 75) (.s 1 82)
  (.n 93 (.s 2 91) (.s 4 89) (.n 20 (.s 2 18) (.s 1 20) (.n 85 (.n 87 (.s 2 85) (.n 36 (.s 8 28)
  (.s 36 36) (.n 12 (.n 86 (.n 19 (.s 7 12) (.n 24 (.s 12 12) (.n 43 (.s 43 43) (.s 19 24) (.g 5
  43 5)) (.g 24 24 5)) (.g 19 19 5)) (.s 1 86) (.g 5 36 5)) (.s 1 11) (.g 12 36 5))) (.g 20 22 5))
  (.s 4 85) (.g 20 20 5))))) (.s 14 14) (.g 5 28 5)) (.s 4 14) (.g 15 18 5)) (.s 1 6) (.g 5 10
  7))) (.s 14 75) (.g 15 15 5)) (.g 22 22 5)) (.g 15 22 5)) (.g 5 22 5))) (.s 14 77) (.g 5 41 5))
  (.s 1 3) (.g 3 41 3))

def tree11_93_4 : Tree :=
  .n 1 (.s 1 1) (.n 7 (.n 15 (.s 7 8) (.s 1 15) (.n 17 (.n 87 (.n 80 (.s 7 80) (.n 81 (.s 12 69)
  (.s 1 80) (.n 18 (.s 18 69) (.n 79 (.s 8 79) (.s 1 79) (.n 14 (.s 2 12) (.s 4 14) (.g 14 20 5)))
  (.g 18 18 5))) (.g 15 20 5)) (.n 71 (.s 2 69) (.s 16 71) (.n 81 (.s 12 69) (.s 6 81) (.n 91 (.s
  22 69) (.s 4 87) (.n 9 (.s 2 7) (.n 13 (.n 18 (.n 31 (.s 13 18) (.n 14 (.s 2 12) (.n 23 (.n 41
  (.s 18 23) (.n 55 (.n 82 (.s 13 69) (.s 41 41) (.n 32 (.s 23 32) (.s 1 31) (.g 5 32 5))) (.s 14
  41) (.g 5 5 5)) (.g 5 41 5)) (.s 9 14) (.g 23 23 5)) (.n 32 (.n 64 (.s 32 32) (.n 23 (.n 55 (.s
  23 32) (.s 9 55) (.g 5 5 5)) (.s 23 64) (.g 23 23 5)) (.g 5 14 5)) (.s 1 31) (.g 14 32 5))) (.g
  5 31 5)) (.s 9 9) (.g 18 18 5)) (.s 4 9) (.g 13 13 5)) (.g 5 5 9))))) (.n 32 (.n 37 (.s 32 37)
  (.n 21 (.n 33 (.s 12 21) (.s 4 33) (.n 3 (.n 9 (.s 2 7) (.n 13 (.s 8 13) (.s 4 9) (.n 19 (.s 2
  17) (.n 91 (.s 22 69) (.n 18 (.s 3 18) (.s 1 18) (.n 24 (.s 2 22) (.n 25 (.s 3 22) (.s 1 24) (.n
  90 (.s 21 69) (.s 1 90) (.g 20 25 5))) (.g 18 24 5))) (.g 13 33 5)) (.g 13 19 5))) (.g 9 33 5))
  (.s 1 3) (.g 3 3 3))) (.s 16 21) (.g 21 21 5)) (.g 5 37 5)) (.s 16 16) (.g 10 32 5))) (.s 1 16)
  (.g 15 17 5))) (.s 1 6) (.g 7 7 7)) (.g 1 10 1)

def tree11_93_5 : Tree :=
  .n 7 (.n 9 (.s 2 7) (.n 14 (.s 7 7) (.n 13 (.n 18 (.n 23 (.n 55 (.n 15 (.s 2 13) (.s 1 14) (.n 3
  (.n 70 (.n 75 (.n 20 (.s 2 18) (.s 6 14) (.n 78 (.s 3 75) (.s 9 69) (.n 28 (.n 83 (.s 8 75) (.s
  14 69) (.n 17 (.n 19 (.s 2 17) (.n 38 (.s 17 38) (.s 19 19) (.n 88 (.s 13 75) (.s 19 69) (.g 5
  38 5))) (.g 19 19 5)) (.n 11 (.s 2 11) (.s 6 11) (.n 27 (.s 27 28) (.n 67 (.s 2 65) (.n 33 (.n
  61 (.s 28 33) (.s 6 61) (.g 5 11 5)) (.s 6 27) (.g 5 33 5)) (.g 11 11 5)) (.g 11 27 5))) (.n 16
  (.s 2 16) (.n 21 (.s 2 21) (.n 72 (.s 2 70) (.n 85 (.n 25 (.s 2 23) (.s 4 21) (.n 90 (.n 87 (.s
  2 85) (.n 27 (.s 27 28) (.s 6 21) (.n 92 (.s 2 90) (.n 88 (.s 2 88) (.s 1 87) (.n 26 (.s 2 26)
  (.n 36 (.s 8 28) (.s 36 36) (.n 86 (.n 91 (.n 93 (.s 2 91) (.s 1 92) (.n 43 (.s 43 43) (.s 26
  43) (.g 5 43 5))) (.s 1 91) (.g 10 36 5)) (.s 1 86) (.g 5 36 5))) (.g 17 26 5))) (.g 20 27 5)))
  (.g 17 25 5)) (.s 21 69) (.g 20 25 5))) (.s 16 69) (.g 20 20 5)) (.g 10 17 5)) (.g 17 21 5)) (.g
  16 17 5)))) (.s 14 14) (.g 5 28 5)))) (.s 6 69) (.g 15 15 5)) (.s 1 69) (.g 10 15 5)) (.s 1 3)
  (.g 3 15 5))) (.s 14 55) (.g 5 5 5)) (.s 9 14) (.g 5 23 5)) (.s 4 14) (.g 10 18 5)) (.s 1 13)
  (.g 5 13 5)) (.g 14 14 5)) (.g 9 9 5)) (.s 1 6) (.g 5 5 7)

def tree11_93_6 : Tree :=
  .n 79 (.s 2 77) (.s 1 79) (.n 24 (.s 12 12) (.n 89 (.s 12 77) (.s 4 85) (.n 74 (.s 3 74) (.s 1
  74) (.n 11 (.s 3 8) (.n 17 (.n 22 (.n 19 (.s 2 17) (.n 29 (.s 12 17) (.n 34 (.s 12 22) (.n 60
  (.s 17 60) (.n 39 (.s 17 22) (.n 55 (.s 22 55) (.n 25 (.s 3 22) (.s 1 24) (.n 30 (.s 8 22) (.s 1
  29) (.n 16 (.s 8 8) (.s 16 39) (.n 7 (.n 13 (.n 18 (.n 28 (.n 66 (.n 71 (.n 76 (.n 81 (.n 86 (.n
  91 (.n 70 (.s 7 70) (.n 90 (.s 13 77) (.n 84 (.s 2 84) (.s 1 84) (.n 23 (.n 21 (.s 2 21) (.s 21
  34) (.n 82 (.n 87 (.n 26 (.s 2 26) (.s 26 29) (.n 92 (.n 33 (.s 33 33) (.s 1 33) (.n 83 (.s 2
  81) (.n 88 (.s 2 86) .k (.g 10 33 5)) (.g 5 33 5))) (.s 1 92) (.g 21 26 5))) (.s 6 87) (.g 21 21
  5)) (.s 11 82) (.g 16 21 5))) (.s 1 23) (.g 16 23 5))) (.g 15 30 5)) (.g 5 20 5)) (.s 6 85) (.g
  16 30 5)) (.s 1 85) (.g 16 25 5)) (.s 1 80) (.g 16 20 5)) (.s 1 75) (.g 15 16 5)) (.s 4 71) (.g
  10 16 5)) (.s 1 65) (.g 5 16 5)) (.s 1 28) (.g 16 28 5)) (.s 1 18) (.g 16 18 5)) (.s 1 13) (.g
  13 16 5)) (.s 1 6) (.g 10 16 7))))) (.g 5 5 5)) (.g 5 39 5)) (.g 5 10 5)) (.g 10 34 5)) (.g 5 29
  5)) (.g 5 19 5)) (.s 11 11) (.g 22 22 5)) (.s 6 11) (.g 17 17 5)) (.n 33 (.n 66 (.s 33 33) (.s 1
  65) (.g 10 11 5)) (.s 9 24) (.g 11 33 5))))) (.g 10 24 5))

def tree11_93_7 : Tree :=
  .n 81 (.n 79 (.s 2 79) (.s 14 79) (.n 29 (.s 7 22) (.n 84 (.s 3 81) (.s 9 84) (.n 34 (.s 12 22)
  (.n 89 (.s 8 81) (.s 4 89) (.n 39 (.s 17 22) (.n 55 (.n 73 (.s 8 73) (.s 34 39) (.n 13 (.n 78
  (.s 3 78) (.s 39 39) (.n 28 (.n 27 (.s 27 28) (.n 33 (.s 22 33) (.s 1 33) (.n 11 (.s 2 11) (.s
  11 16) (.g 11 33 5))) (.g 5 27 5)) (.s 1 28) (.g 5 28 5))) (.s 1 13) (.g 13 15 5))) (.s 16 39)
  (.g 5 5 5)) (.g 5 39 5))) (.g 5 34 5))) (.g 5 29 5))) (.n 65 (.n 80 (.n 85 (.n 90 (.n 67 (.s 2
  65) (.s 14 67) (.n 11 (.s 3 8) (.n 27 (.n 82 (.s 2 80) (.s 1 81) (.n 32 (.n 87 (.s 2 85) (.s 6
  81) (.n 92 (.s 2 90) (.s 1 92) (.n 33 (.s 32 33) (.s 14 19) (.n 83 (.s 2 83) (.n 13 (.n 21 (.s 8
  13) (.n 42 (.n 55 (.s 13 42) (.n 84 (.s 42 42) (.s 1 83) (.n 34 (.s 2 32) (.s 21 34) (.g 5 34
  5))) (.g 5 5 5)) (.s 21 21) (.g 5 42 5)) (.g 21 21 5)) (.s 1 13) (.n 29 (.s 2 27) (.n 34 (.s 2
  32) (.n 63 (.s 2 63) (.s 29 34) (.g 5 13 5)) (.g 13 34 5)) (.g 13 29 5))) (.g 5 33 5))))) (.s 16
  16) (.g 5 32 5))) (.s 11 16) (.g 5 27 5)) (.g 11 11 5))) (.s 9 81) (.g 15 30 5)) (.s 4 81) (.g
  10 30 5)) (.s 1 80) (.g 5 30 5)) (.s 16 65) (.g 5 15 5)) (.n 18 (.n 11 (.s 3 8) (.n 26 (.s 8 18)
  (.n 27 (.n 29 (.s 2 27) (.n 55 (.n 37 (.s 18 37) (.s 11 26) (.n 87 (.n 82 (.s 27 55) (.s 11 82)
  (.n 32 (.s 32 55) (.s 6 26) (.g 5 32 5))) (.s 6 87) (.g 5 37 5))) (.s 26 29) (.g 5 5 5)) (.n 79
  (.n 89 (.n 87 (.s 2 87) (.s 6 87) (.n 13 (.n 37 (.n 31 (.s 13 18) (.n 42 (.s 37 42) (.s 11 31)
  (.n 92 (.s 3 89) (.s 1 92) (.g 5 42 5))) (.g 5 31 5)) (.s 11 26) (.g 5 37 5)) (.s 1 13) (.g 13
  29 5))) (.s 4 89) (.g 15 29 5)) (.s 14 79) (.g 5 29 5))) (.s 1 26) (.g 5 27 5)) (.g 10 26 5))
  (.g 11 25 5)) (.s 1 18) (.g 18 18 5))

def tree11_93_8 : Tree :=
  .n 77 (.n 65 (.s 12 65) (.n 75 (.s 2 75) (.n 80 (.s 3 77) (.n 85 (.s 8 77) tree11_93_6 (.g 20 20
  5)) (.g 15 20 5)) (.g 10 20 5)) (.g 5 15 5)) (.n 16 (.s 8 8) (.s 16 77) (.n 71 (.n 76 (.n 81 (.n
  63 (.s 8 63) (.s 14 63) (.n 13 (.n 68 (.s 3 68) (.s 9 68) (.n 7 (.n 19 (.s 7 12) (.n 73 (.s 2
  71) (.s 4 73) (.n 23 (.n 79 (.s 2 79) (.s 14 79) (.n 24 (.s 12 12) (.n 83 (.s 2 81) (.s 6 77)
  (.n 33 (.n 66 (.s 33 33) (.n 60 (.n 78 (.s 2 76) (.s 1 77) (.n 84 (.s 3 81) (.s 9 84) (.n 89 (.s
  8 81) (.s 4 89) (.n 25 (.s 2 23) (.s 1 24) (.n 86 (.n 38 (.s 33 38) (.s 14 24) (.n 88 (.s 2 86)
  (.n 22 (.n 34 (.s 12 22) (.n 55 (.s 22 33) (.n 17 (.n 39 (.s 17 22) (.n 11 (.s 2 11) (.s 11 55)
  (.n 27 (.s 27 33) (.s 27 39) (.g 11 27 5))) (.g 5 39 5)) (.s 17 17) (.g 16 17 5)) (.g 5 5 5))
  (.g 5 34 5)) (.s 22 66) (.g 16 22 5)) (.g 5 38 5))) (.s 9 77) (.g 16 25 5)))))) (.s 6 60) (.g 5
  10 5)) (.g 5 16 5)) (.s 9 24) (.g 5 33 5))) (.g 10 24 5))) (.s 4 19) (.g 5 23 5))) (.g 5 19 5))
  (.s 1 6) (.g 7 16 5))) (.s 1 13) (.g 5 13 5))) (.s 4 77) (.g 16 20 5)) (.s 1 76) (.g 15 16 5))
  (.s 6 71) (.g 10 16 5))) (.n 7 (.n 16 (.s 8 8) (.n 19 (.s 7 12) (.n 17 (.n 22 (.n 25 (.s 3 22)
  (.s 6 19) (.n 30 (.s 8 22) (.s 14 16) tree11_93_7)) (.s 6 16) (.g 10 22 5)) (.s 1 16) (.g 15 17
  5)) (.g 5 19 5)) (.g 16 16 5)) (.s 1 6) (.g 7 7 7))

def tree11_93_9 : Tree :=
  .n 93 (.n 85 (.s 8 85) (.n 81 (.s 12 81) (.s 4 81) (.n 18 (.n 16 (.s 2 16) (.n 26 (.s 8 18) (.n
  91 (.s 2 91) (.s 6 85) (.n 23 (.n 36 (.s 18 18) (.n 31 (.s 8 23) (.n 41 (.s 18 23) (.n 55 (.n 32
  (.s 23 32) (.s 1 31) (.n 82 (.n 57 (.s 2 55) (.s 16 41) (.n 7 (.n 19 (.s 7 12) (.n 60 (.n 67 (.s
  7 60) (.s 26 41) (.n 17 (.n 27 (.s 27 55) (.s 1 26) (.n 77 (.s 17 60) (.s 36 41) (.g 5 27 5)))
  (.s 1 16) (.g 5 17 5))) (.s 19 41) (.g 5 10 5)) (.g 5 19 5)) (.s 1 6) (.g 5 7 5))) (.s 41 41)
  (.g 5 32 5))) (.s 14 41) (.g 5 5 5)) (.g 5 41 5)) (.g 5 31 5)) (.g 10 36 5)) (.s 9 14) (.g 23 23
  5))) (.g 10 26 5)) (.g 16 20 5)) (.s 4 14) (.g 18 18 5))) (.g 20 20 5)) tree11_93_8 (.n 7 (.n 28
  (.n 24 (.s 12 12) (.n 19 (.s 7 12) (.n 33 (.n 38 (.n 43 (.n 55 (.s 12 43) (.n 30 (.s 2 28) (.s 6
  24) (.n 18 (.n 31 (.s 2 31) (.s 24 31) (.n 81 (.s 38 43) (.n 61 (.s 18 43) (.s 6 55) (.n 11 (.s
  3 8) (.n 26 (.s 2 26) (.s 26 55) (.n 22 (.n 76 (.s 33 43) (.n 65 (.s 22 43) (.s 11 65) (.g 5 15
  5)) (.g 5 26 5)) (.s 11 11) (.g 22 26 5))) (.g 5 11 5))) (.g 5 31 5))) (.s 1 18) (.g 18 30 5)))
  (.g 5 5 5)) (.s 19 24) (.g 5 43 5)) (.s 14 24) (.g 10 38 5)) (.s 9 24) (.g 15 33 5)) (.g 5 19
  5)) (.g 24 24 5)) (.s 14 14) (.g 20 28 5)) (.s 1 6) (.g 10 20 7))

def tree11_93_10 : Tree :=
  .n 69 (.n 77 (.s 8 69) (.n 71 (.s 2 69) (.s 6 71) (.n 16 (.s 8 8) (.n 61 (.s 8 61) (.s 16 61)
  (.n 1 (.s 1 1) (.n 14 (.n 7 (.s 7 7) (.s 1 6) (.n 83 (.s 14 69) (.s 6 77) (.g 10 10 7))) (.n 13
  (.n 11 (.s 2 11) (.n 21 (.s 8 13) (.n 15 (.s 2 13) (.s 1 14) tree11_93_3) (.g 5 21 5)) (.g 5 11
  5)) (.s 1 13) (.g 13 13 5)) (.n 12 (.n 73 (.n 65 (.s 8 65) (.n 64 (.n 20 (.s 8 12) (.s 4 16) (.n
  75 (.s 2 73) (.n 85 (.s 12 73) (.n 79 (.n 32 (.s 32 32) (.s 16 16) (.n 91 (.s 12 79) (.s 6 85)
  (.g 14 32 5))) (.s 4 75) (.g 14 20 5)) (.g 20 20 5)) (.g 10 20 5))) (.s 1 64) (.g 5 14 5)) (.g
  10 10 5)) (.s 4 73) (.g 14 14 5)) (.s 4 12) (.g 12 14 5))) (.g 1 61 1))) (.g 10 16 5))) (.n 16
  (.s 8 8) (.n 22 (.n 20 (.s 2 20) (.s 4 16) (.n 12 tree11_93_4 (.s 4 12) (.g 12 20 5))) (.s 6 16)
  (.g 10 22 5)) (.g 16 16 5))) (.n 65 (.n 63 (.s 2 63) (.s 6 63) (.n 73 (.s 8 65) (.s 4 69) (.n 1
  (.s 1 1) tree11_93_5 (.g 1 63 1)))) (.s 4 65) (.g 10 10 5)) (.n 12 (.n 14 (.s 2 12) (.n 20 (.s 8
  12) (.s 6 14) (.n 1 (.s 1 1) (.n 3 (.n 15 (.s 3 12) (.s 1 14) (.n 9 (.s 3 9) tree11_93_9 (.g 9
  15 5))) (.s 1 3) (.n 7 (.n 19 (.s 7 12) (.n 33 (.n 21 (.s 12 21) (.n 35 (.s 2 33) (.s 14 21) (.g
  3 5 3)) (.g 21 21 3)) (.s 14 19) (.g 3 3 3)) (.g 5 19 5)) (.s 1 6) (.g 3 3 7))) (.g 1 10 1)))
  (.g 10 14 5)) (.s 6 6) (.g 12 12 5))

def tree11_93_11 : Tree :=
  .n 1 (.s 1 1) (.n 65 (.n 5 (.s 5 65) (.s 1 4) (.n 57 (.s 8 57) (.n 56 (.n 61 (.n 64 (.s 8 56)
  (.n 69 (.s 8 61) (.n 58 (.s 2 56) (.s 1 57) (.n 3 (.n 7 (.n 63 (.s 2 61) (.s 1 63) (.n 12 (.n 9
  (.s 2 7) (.n 66 (.n 74 (.s 8 66) (.n 73 (.s 3 70) (.s 1 73) (.n 14 (.s 2 12) (.n 78 (.s 8 70)
  (.s 4 74) (.n 28 (.s 28 28) (.s 14 14) (.g 5 28 5))) (.g 14 14 5))) (.g 10 10 6)) (.s 9 57) (.g
  6 6 6)) (.g 9 9 5)) (.s 12 57) (.g 6 12 5))) (.s 7 57) (.g 6 7 5)) (.s 1 3) (.g 3 10 5))) (.g 5
  10 6)) (.g 5 5 6)) (.s 4 57) (.g 6 10 5)) (.s 1 56) (.g 5 6 5)) (.g 6 6 5))) (.n 66 (.n 74 (.s 8
  66) (.n 64 (.s 2 64) (.s 1 64) (.n 5 (.n 78 (.s 8 70) (.s 4 74) (.n 3 (.s 2 3) (.s 1 3) (.n 7
  (.s 2 5) (.n 33 (.s 33 33) (.n 14 (.n 40 (.n 12 (.s 2 12) (.n 45 (.s 5 40) (.s 12 33) (.g 6 45
  3)) (.g 12 12 6)) (.s 7 33) (.g 3 10 3)) (.s 7 7) (.g 10 14 6)) (.g 3 3 3)) (.g 3 7 6)))) (.s 1
  4) (.g 5 5 6))) (.g 10 10 6)) (.s 1 65) (.g 6 6 6)) (.n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 35 (.s 35
  35) (.n 36 (.n 28 (.s 8 28) (.n 31 (.s 5 31) (.s 4 31) (.n 7 (.s 2 5) (.s 7 28) (.g 7 31 3)))
  (.g 10 28 3)) (.s 1 35) (.g 3 6 3)) (.g 3 35 3))) (.s 1 4) (.g 10 10 5))) (.n 16 (.s 8 8) (.n 20
  (.n 12 (.s 8 12) (.s 4 12) (.n 72 (.s 2 70) (.n 56 (.n 76 (.s 20 56) (.s 4 72) (.g 10 12 6)) (.s
  16 56) (.g 1 1 6)) (.g 6 12 6))) (.s 4 16) (.g 1 10 1)) (.g 1 6 1))

def tree11_93_12 : Tree :=
  .n 10 (.s 2 8) (.n 6 (.s 2 6) (.s 4 6) (.n 74 (.n 66 (.s 8 66) (.n 76 (.s 2 74) (.s 10 66) (.n
  16 (.s 8 8) (.n 82 (.s 8 74) (.s 16 66) (.n 14 (.n 7 (.s 7 7) (.n 11 (.n 12 (.s 2 12) (.s 4 12)
  (.n 72 (.s 2 72) (.n 88 (.s 14 74) (.s 16 72) (.n 17 (.n 3 (.s 3 8) (.s 3 4) (.n 33 (.n 36 (.n 1
  (.s 1 1) (.n 25 (.s 8 17) (.n 9 (.s 2 9) (.s 1 9) (.n 15 (.s 2 15) (.s 1 15) (.n 34 (.s 2 34)
  (.n 35 (.s 2 33) (.s 1 34) (.n 26 (.n 65 (.n 40 (.s 14 26) (.n 39 (.s 26 39) (.s 1 39) (.g 3 9
  3)) (.g 9 40 3)) (.s 1 65) (.g 3 35 3)) (.s 1 25) (.g 26 35 3))) (.g 15 34 3)))) (.g 3 25 6))
  (.g 3 76 1)) (.s 36 36) (.g 3 6 3)) (.s 33 33) (.g 3 3 3))) (.s 7 10) (.g 17 17 6))) (.g 6 12
  6))) (.s 4 7) (.g 11 11 6)) (.g 6 7 7)) (.s 4 10) (.g 14 14 6))) (.g 6 16 6))) (.g 6 6 6))
  tree11_93_0 (.n 14 tree11_93_1 (.s 4 10) (.g 6 14 6)))) (.n 6 (.s 2 6) (.n 5 (.n 3 (.s 2 3) (.s
  3 3) tree11_93_2) (.n 1 (.s 1 1) (.s 1 4) (.n 11 (.n 3 (.s 3 8) (.s 3 3) (.n 13 (.s 2 11) (.n 9
  (.s 2 9) (.s 4 5) (.n 19 (.s 8 11) (.s 6 13) (.g 1 9 1))) (.g 1 3 1))) (.s 5 6) (.g 1 1 1)))
  tree11_93_10) (.n 70 tree11_93_11 (.n 66 (.n 74 (.s 8 66) (.s 4 70) (.g 10 10 6)) (.s 4 66) (.g
  6 6 6)) (.g 6 10 6)))

def tree11_93_13 : Tree :=
  .n 44 (.n 49 (.s 5 44) (.n 88 (.s 44 44) (.n 78 (.n 89 (.n 39 (.s 5 39) (.s 1 38) (.n 6 (.n 15
  (.s 6 9) (.n 42 (.s 2 42) (.s 4 38) (.n 12 (.s 6 6) (.n 53 (.s 9 44) (.s 4 49) (.n 13 (.n 23 (.n
  55 (.s 23 55) (.n 43 (.n 86 (.s 43 43) (.n 34 (.s 9 34) (.s 4 34) (.n 87 (.s 2 87) (.s 1 86) (.n
  26 (.s 13 13) (.s 12 26) (.g 26 34 3)))) (.g 14 45 3)) (.s 12 43) (.g 8 8 3)) (.g 14 14 3)) (.s
  15 23) (.g 3 23 3)) (.s 1 12) (.g 13 13 3))) (.g 3 12 3))) (.g 3 15 3)) (.s 1 6) (.g 6 6 3)))
  (.s 1 88) (.g 3 14 8)) (.s 10 78) (.g 3 3 8)) (.g 8 8 8)) (.g 8 14 3)) (.n 43 (.n 88 (.n 52 (.s
  9 43) (.n 86 (.s 2 86) (.n 83 (.s 5 83) (.n 34 (.s 9 34) (.s 4 34) (.n 48 (.s 5 43) (.s 4 44)
  (.n 18 (.s 9 9) (.n 79 (.s 9 79) (.s 4 79) (.n 6 (.n 26 (.n 15 (.s 6 9) (.n 13 (.s 13 13) (.n 90
  (.s 2 88) (.s 4 86) (.n 29 (.n 93 (.s 5 88) (.s 7 86) (.n 32 (.s 6 26) (.n 37 (.s 6 37) (.s 1
  37) (.n 67 (.n 17 (.s 9 17) (.s 1 17) (.n 61 (.s 6 61) (.n 60 (.n 28 (.s 2 26) (.s 4 28) (.n 24
  (.s 2 24) (.n 62 (.s 2 60) (.s 1 61) (.n 12 (.s 6 6) (.s 1 12) (.n 23 (.s 6 23) (.s 1 23) (.g 12
  23 3)))) (.g 24 28 3))) (.s 1 60) (.g 3 60 3)) (.g 17 17 3))) (.s 15 52) (.g 3 37 3))) (.g 32 34
  3))) (.s 15 29) (.g 29 34 3))) (.g 8 13 3)) (.g 3 15 3)) (.s 18 26) (.g 26 26 3)) (.s 1 6) (.g
  11 14 6))) (.g 3 18 3)))) (.g 11 45 3)) (.g 14 45 3)) (.g 11 14 3)) (.s 44 44) (.g 8 8 8)) (.s 1
  43) (.g 8 8 3)) (.g 3 14 3)

def tree11_93_14 : Tree :=
  .n 56 (.n 58 (.s 2 56) (.n 54 (.s 2 54) (.s 4 54) (.n 3 (.n 6 (.s 3 3) (.n 7 (.n 59 (.s 3 56)
  (.s 1 58) (.n 9 (.s 2 7) (.n 10 (.s 3 7) (.s 1 9) (.n 29 (.n 63 (.s 7 56) (.n 31 (.s 2 29) (.n
  85 (.s 29 56) (.n 22 (.s 7 22) (.s 9 22) (.n 72 (.n 89 (.n 75 (.s 3 72) (.n 17 (.s 17 72) (.s 17
  58) (.g 17 22 5)) (.g 8 22 5)) (.s 4 85) (.g 22 22 5)) (.s 9 63) (.g 5 22 5))) (.g 5 8 8)) (.g 8
  31 5)) (.g 8 10 5)) (.s 29 29) (.g 10 29 5))) (.g 5 9 5))) (.s 1 6) (.g 5 7 8)) (.g 6 6 8)) (.s
  1 3) (.g 3 54 3))) (.g 5 8 5)) (.n 55 (.n 57 (.s 2 55) (.s 1 56) (.n 3 (.n 6 (.s 3 3) (.n 58 (.s
  3 55) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 29 (.n 60 (.n 31 (.s 2 29) (.n 63 (.s 3 60) (.n 87 (.n
  90 (.s 3 87) (.n 62 (.s 2 60) (.s 1 62) (.n 12 (.n 9 (.s 2 7) (.n 65 (.n 27 (.s 2 27) (.s 4 27)
  (.n 77 (.s 12 65) (.n 30 (.s 30 30) (.s 1 30) (.n 89 (.s 2 87) (.s 1 89) (.n 14 (.s 2 12) (.s 14
  63) (.g 14 30 5)))) (.g 5 27 5))) (.s 9 56) (.g 10 10 5)) (.g 8 9 5)) (.s 6 6) (.g 5 12 5))) (.g
  8 10 8)) (.s 31 56) (.g 5 10 8)) (.g 8 10 5)) (.g 8 31 5)) (.s 4 56) (.g 5 10 5)) (.s 29 29) (.g
  10 29 5))) (.s 1 6) (.g 5 7 5)) (.g 5 8 5)) (.g 6 6 5)) (.s 1 3) (.n 52 (.n 53 (.s 2 53) (.n 54
  (.s 2 52) (.s 1 53) (.g 3 54 3)) (.g 3 5 5)) (.s 4 52) (.g 5 52 3)))) (.s 1 55) (.g 5 5 5)) (.n
  3 (.n 6 (.s 3 3) (.n 7 (.n 10 (.s 3 7) (.s 4 6) (.n 55 (.n 58 (.s 3 55) (.n 29 (.n 31 (.s 2 29)
  (.n 62 (.s 7 55) (.s 4 58) (.n 12 (.n 9 (.s 2 7) (.n 32 (.s 3 29) (.s 1 31) (.n 15 (.s 3 12) (.s
  6 9) (.n 24 (.s 12 12) (.n 82 (.n 75 (.s 7 75) (.n 22 (.s 7 22) (.s 9 22) (.n 17 (.s 12 17) (.s
  17 58) (.g 17 22 5))) (.g 15 15 5)) (.s 24 58) (.g 5 32 5)) (.g 15 24 5)))) (.g 8 9 5)) (.s 6 6)
  (.g 5 12 5))) (.g 8 31 5)) (.s 29 29) (.g 10 29 5)) (.g 5 8 5)) (.n 61 (.n 58 (.s 3 58) (.n 63
  (.s 2 61) (.n 29 (.n 31 (.s 2 29) (.n 59 (.s 2 59) (.s 1 58) (.n 9 (.s 2 7) (.n 64 (.s 3 61) (.s
  1 63) (.n 14 (.s 7 7) (.n 27 (.s 2 27) (.s 4 27) (.n 12 (.n 22 (.s 7 22) (.s 9 22) (.n 17 (.s 12
  17) (.s 14 17) (.g 17 22 5))) (.s 6 6) (.g 12 27 5))) (.g 5 14 5))) (.g 5 9 5))) (.g 8 31 5))
  (.s 29 29) (.g 10 29 5)) (.g 8 10 5)) (.g 5 8 5)) (.s 6 55) (.g 8 8 5)) (.g 5 5 5))) (.s 1 6)
  (.g 5 7 8)) (.g 5 6 5)) (.s 1 3) (.g 3 8 5))

def tree11_93_15 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.s 1 3) (.n 38 (.n 33 (.s 5 33) (.n 43 (.s 5 38) (.n 10 (.s 5 5) (.s 10 33)
  (.n 47 (.n 40 (.s 2 38) (.n 45 (.s 2 45) (.n 85 (.s 38 47) (.s 40 45) (.g 3 10 8)) (.g 8 10 3))
  (.g 3 10 3)) (.s 4 43) (.g 10 10 3))) (.g 8 8 3)) (.g 3 3 3)) (.n 45 (.n 43 (.s 2 43) (.n 47 (.s
  2 45) (.s 4 43) (.n 10 (.s 5 5) (.n 33 (.n 78 (.s 33 45) (.n 77 (.n 82 (.s 5 77) (.s 4 78) (.g 8
  47 3)) (.s 1 77) (.g 3 47 3)) (.g 3 3 8)) (.s 10 33) (.g 3 3 3)) (.g 10 10 3))) (.g 8 8 3)) (.n
  83 (.n 88 (.s 5 83) (.n 43 (.n 7 (.s 2 5) (.s 7 38) (.n 41 (.s 2 41) (.s 4 41) (.g 7 7 3))) (.s
  43 45) (.g 8 8 3)) (.g 8 8 8)) (.s 38 45) (.g 3 8 8)) (.n 10 (.s 5 5) (.n 9 (.n 11 (.s 2 9) (.s
  1 10) (.n 7 (.s 2 5) (.n 14 (.s 5 9) (.s 4 10) tree11_93_13) (.g 7 11 3))) (.s 1 9) (.g 9 9 3))
  (.g 8 10 3))) (.g 3 8 3))) (.s 1 4) (.n 84 (.n 82 (.s 2 82) (.n 86 (.s 2 84) (.s 4 82) (.n 3 (.n
  6 (.s 3 3) (.n 7 (.n 88 (.n 9 (.s 2 7) (.n 81 (.s 3 81) (.s 1 81) (.n 18 (.n 10 (.s 3 7) (.s 1
  9) (.n 90 (.s 2 88) (.n 91 (.s 3 88) (.s 1 90) (.n 41 (.n 14 (.s 7 7) (.n 23 (.s 18 23) (.s 9
  14) (.g 23 23 5)) (.g 5 14 8)) (.s 41 41) (.g 5 41 5))) (.g 8 10 8))) (.s 9 9) (.g 18 18 5)))
  (.g 5 9 8)) (.s 6 82) (.g 8 8 8)) (.s 1 6) (.g 7 7 8)) (.g 6 8 8)) (.s 1 3) (.n 78 (.n 83 (.n 6
  (.s 6 78) (.n 80 (.s 2 78) (.n 7 (.n 40 (.n 9 (.s 2 7) (.n 38 (.s 2 38) (.n 37 (.n 35 (.s 2 35)
  (.n 36 (.n 81 (.s 2 81) (.s 1 80) (.n 18 (.s 18 18) (.s 9 9) (.g 18 18 5))) (.s 1 35) (.g 5 36
  5)) (.g 3 5 3)) (.s 1 37) (.g 5 5 3)) (.g 3 8 3)) (.g 5 9 8)) (.s 40 40) (.g 5 8 3)) (.s 1 6)
  (.g 7 7 8)) (.g 3 5 8)) (.g 6 8 8)) (.s 1 82) (.g 3 8 8)) (.s 4 78) (.g 3 3 8)))) (.g 5 5 8))
  (.n 85 (.n 88 (.n 83 (.s 2 83) (.s 1 83) (.n 3 (.s 3 85) (.s 1 3) (.g 3 8 8))) (.s 4 84) (.g 8 8
  8)) (.s 1 84) (.g 5 8 8)) tree11_93_14)

def tree11_93_16 : Tree :=
  .n 13 (.n 11 (.s 2 11) (.n 15 (.s 2 13) (.s 4 11) (.n 5 (.s 5 13) (.n 9 (.s 9 9) (.s 4 5) (.n 26
  (.s 13 13) (.n 16 (.s 2 16) (.s 5 11) (.n 6 (.n 3 (.s 3 3) (.n 31 (.s 13 18) (.s 5 26) (.n 7 (.s
  6 7) (.s 3 4) (.g 7 15 1))) (.g 3 3 1)) (.s 5 6) (.g 1 6 1))) (.g 8 9 1))) (.g 1 5 1))) (.g 1 1
  1)) (.n 9 (.s 9 9) (.s 4 9) (.n 26 (.n 7 (.n 11 (.s 7 11) (.n 25 (.s 7 18) (.n 24 (.s 2 24) (.s
  11 13) (.n 14 (.s 7 7) (.s 11 14) (.g 1 14 1))) (.g 8 8 1)) (.g 1 1 1)) (.n 11 (.n 20 (.s 2 18)
  (.s 7 13) (.n 3 (.n 37 (.s 11 26) (.n 30 (.n 19 (.s 11 19) (.n 6 (.s 3 3) (.s 6 7) (.n 23 (.s 3
  23) (.s 4 19) (.g 6 8 1))) (.g 1 9 1)) (.s 7 30) (.g 1 20 1)) (.g 8 20 1)) (.s 3 4) (.g 3 8 1)))
  (.s 4 7) (.g 1 1 1)) (.n 24 (.s 2 24) (.n 11 (.n 20 (.s 2 18) (.s 4 20) (.n 37 (.s 11 26) (.s 13
  24) (.g 8 20 1))) (.s 11 13) (.g 1 1 1)) (.g 7 8 1))) (.s 13 13) (.g 8 9 1))) (.n 27 (.n 25 (.s
  2 25) (.n 29 (.s 2 27) (.s 4 25) (.n 3 (.n 21 (.s 3 18) (.s 4 21) (.n 6 (.s 3 3) (.n 10 (.n 12
  (.s 2 10) (.s 6 6) (.g 8 12 1)) (.s 4 6) (.g 10 10 1)) (.g 6 6 1))) (.n 7 (.n 11 (.s 7 11) (.n
  14 (.s 7 7) (.s 3 11) (.n 36 (.s 18 18) (.s 11 25) (.g 13 14 1))) (.g 1 1 1)) (.s 3 4) (.g 7 13
  1)) (.g 1 3 1))) (.g 8 8 1)) (.n 23 (.n 25 (.s 2 23) (.n 21 (.s 2 21) (.s 4 21) (.n 31 (.n 29
  (.s 2 29) (.s 4 25) (.n 46 (.s 23 23) (.n 19 (.n 12 (.s 12 19) (.n 38 (.s 19 19) (.n 6 (.n 11
  (.n 3 (.s 3 3) (.n 7 (.s 7 11) (.s 3 4) (.g 7 13 1)) (.g 1 3 1)) (.s 11 27) (.g 1 1 1)) (.s 6 6)
  (.g 6 6 1)) (.g 8 21 1)) (.g 8 12 1)) (.s 19 27) (.g 1 19 1)) (.g 8 29 1))) (.s 4 27) (.g 1 21
  1))) (.g 8 8 1)) (.s 4 23) (.g 1 13 1)) (.n 9 (.s 9 9) (.n 5 (.n 3 (.s 2 3) (.n 23 (.s 5 18) (.n
  7 (.s 2 5) (.s 3 4) (.n 20 (.s 2 18) (.s 3 20) (.n 36 (.s 18 18) (.n 72 (.n 74 (.s 2 72) (.n 77
  (.s 5 72) (.s 3 74) (.g 1 13 7)) (.g 1 1 8)) (.s 36 36) (.g 1 8 7)) (.g 7 20 1)))) (.g 1 13 1))
  (.g 1 3 1)) (.s 4 5) (.g 5 13 1)) (.g 9 9 1)))

def tree11_93_17 : Tree :=
  .n 12 (.n 14 (.s 2 12) (.s 4 14) (.n 24 (.s 12 12) (.n 6 (.s 6 6) (.s 6 18) (.n 7 (.n 9 (.s 2 7)
  (.s 9 9) (.n 19 (.s 7 12) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 4 21) (.g 8 8 1)) (.g 6 6
  1)) (.s 4 19) (.g 6 8 1)) (.g 1 9 1))) (.n 25 (.n 31 (.n 37 (.s 12 25) (.n 56 (.s 25 31) (.n 61
  (.n 63 (.s 2 61) (.s 7 56) (.g 1 8 6)) (.s 24 37) (.g 1 6 6)) (.g 1 1 6)) (.g 14 14 1)) (.s 7
  24) (.g 8 14 1)) (.s 7 18) (.g 8 8 1)) (.n 22 (.n 11 (.s 11 11) (.n 29 (.n 17 (.s 12 17) (.n 31
  (.s 2 29) (.n 62 (.n 74 (.s 12 62) (.n 91 (.s 29 62) (.s 17 74) (.g 14 14 7)) (.g 6 14 6)) (.s
  31 31) (.g 1 7 6)) (.g 8 14 1)) (.g 1 7 1)) (.s 11 18) (.g 6 14 1)) (.g 1 1 1)) (.s 4 18) (.g 6
  7 1)))) (.g 1 14 1))) (.n 7 (.n 9 (.s 2 7) (.s 9 9) (.n 14 (.s 7 7) (.s 4 14) (.n 24 (.n 26 (.s
  2 24) (.n 31 (.s 7 24) (.n 22 (.s 2 22) (.s 4 18) (.n 5 (.s 2 5) (.s 5 26) (.g 5 8 1))) (.g 8 14
  1)) (.g 8 9 1)) (.s 12 12) (.g 1 14 1)))) (.n 11 (.n 9 (.s 2 9) (.s 9 9) (.n 19 (.n 22 (.s 11
  11) (.s 4 18) (.n 5 (.n 14 (.s 5 14) (.s 4 14) (.n 24 (.s 5 19) (.s 12 12) (.g 1 14 1))) (.s 5
  7) (.g 5 8 1))) (.s 7 12) (.g 1 9 1))) (.s 4 7) (.g 1 1 1)) (.n 24 (.n 22 (.s 2 22) (.s 4 18)
  (.n 6 (.n 30 (.s 6 24) (.s 12 18) (.n 14 (.n 20 (.s 6 14) (.n 38 (.s 14 24) (.s 18 20) (.g 7 22
  1)) (.g 1 20 1)) (.s 4 14) (.g 7 14 1))) (.s 6 6) (.g 6 7 1))) (.s 12 12) (.g 7 8 1))) (.n 22
  (.n 11 (.s 11 11) (.n 29 (.n 7 (.s 7 22) (.s 4 7) (.n 24 (.s 2 22) (.n 28 (.n 20 (.s 2 20) (.s 4
  20) (.n 36 (.n 30 (.s 2 28) (.n 72 (.s 36 36) (.n 41 (.n 83 (.n 77 (.s 36 41) (.n 81 (.s 2 81)
  (.s 4 77) (.g 1 8 8)) (.g 7 7 7)) (.s 11 72) (.g 8 12 7)) (.s 11 30) (.g 12 20 1)) (.g 1 8 7))
  (.g 1 20 1)) (.s 18 18) (.g 7 20 1))) (.s 4 24) (.g 7 12 1)) (.g 7 8 1))) (.s 11 18) (.g 8 12
  1)) (.g 1 1 1)) (.s 4 18) (.g 1 12 1))

def tree11_93_18 : Tree :=
  .n 8 (.n 6 (.s 2 6) (.s 3 3) (.n 7 (.s 2 5) (.n 46 (.s 2 44) (.n 10 (.s 2 8) (.s 3 7) (.n 52 (.s
  8 44) (.n 39 (.s 5 39) (.s 7 39) (.n 24 (.n 26 (.s 2 24) (.s 26 26) (.n 88 (.s 44 44) (.n 81 (.n
  89 (.s 8 81) (.s 1 88) (.g 4 49 4)) (.s 7 81) (.g 6 39 4)) (.g 26 26 4))) (.n 48 (.n 50 (.s 2
  48) (.n 74 (.n 79 (.s 5 74) (.n 22 (.s 22 22) (.s 22 24) (.n 82 (.s 8 74) (.s 3 79) (.g 6 22
  6))) (.g 4 39 4)) (.s 24 50) (.g 10 10 6)) (.g 4 10 4)) (.s 24 24) (.g 6 6 4)) (.n 88 (.s 44 44)
  (.n 81 (.n 89 (.s 8 81) (.s 1 88) (.g 4 49 4)) (.s 7 81) (.g 6 39 4)) (.g 10 24 6)))) (.g 6 10
  4))) (.g 4 6 4)) (.g 6 7 4))) (.n 9 (.n 7 (.s 2 5) (.s 1 7) (.n 6 (.n 50 (.s 6 44) (.n 11 (.s 2
  9) (.s 3 8) (.n 51 (.n 58 (.n 53 (.s 2 51) (.s 3 50) (.n 10 (.s 5 5) (.n 13 (.n 71 (.s 13 58)
  (.n 74 (.n 18 (.s 5 13) (.s 8 10) (.n 61 (.s 13 61) (.s 10 61) (.g 7 18 4))) (.s 3 71) (.g 4 7
  7)) (.g 4 4 7)) (.s 3 10) (.g 4 13 4)) (.g 7 10 4))) (.s 8 50) (.g 11 11 4)) (.s 1 50) (.g 4 11
  4))) (.g 7 7 4)) (.s 3 3) (.g 6 7 4))) (.s 1 8) (.g 4 9 4)) (.n 88 (.s 44 44) (.n 89 (.n 87 (.s
  2 87) (.s 1 87) (.n 7 (.s 2 5) (.n 91 (.s 2 89) (.s 3 88) (.n 6 (.n 11 (.s 5 6) (.n 10 (.s 5 5)
  (.s 1 10) (.n 45 (.s 44 45) (.n 50 (.s 6 44) (.n 43 (.n 48 (.s 5 43) (.s 3 45) (.g 4 8 4)) (.s 7
  43) (.g 8 43 4)) (.g 4 10 4)) (.g 10 45 4))) (.g 4 11 8)) (.s 1 6) (.g 6 49 4))) (.g 7 8 8)))
  (.s 1 88) (.g 4 49 4)) (.g 8 8 8))

def tree11_93_19 : Tree :=
  .n 86 (.s 2 84) (.n 90 (.s 6 84) (.n 48 (.n 37 (.n 39 (.s 2 37) (.s 3 39) (.n 83 (.n 47 (.s 37
  47) (.s 5 42) (.n 91 (.n 7 (.s 7 37) (.n 79 (.n 81 (.s 2 79) (.s 5 81) (.n 85 (.s 2 83) (.s 1
  85) (.n 10 (.n 93 (.s 2 91) (.s 3 90) (.n 11 (.s 11 37) (.n 18 (.n 9 (.s 9 9) (.n 12 (.s 2 10)
  (.s 1 11) (.n 33 (.n 35 (.s 2 33) (.s 7 35) (.n 22 (.s 22 22) (.s 11 11) (.g 22 35 4))) (.s 9
  33) (.g 12 33 4))) (.g 4 9 8)) (.s 7 11) (.g 18 39 4)) (.g 11 46 4))) (.s 3 7) (.g 10 39 4))))
  (.s 7 79) (.g 4 39 4)) (.g 4 7 4)) (.s 1 90) (.g 8 47 4))) (.s 3 83) (.g 8 39 4))) (.s 5 37) (.n
  81 (.n 83 (.s 2 81) (.s 3 83) (.n 10 (.n 39 (.n 87 (.s 6 81) (.s 1 86) (.n 91 (.s 10 81) (.s 1
  90) (.n 9 (.s 9 39) (.n 14 (.n 7 (.s 7 7) (.n 12 (.s 2 10) (.s 3 9) (.n 35 (.n 33 (.s 2 33) (.s
  9 33) (.n 22 (.s 22 22) (.n 11 (.n 15 (.n 73 (.s 11 73) (.n 80 (.n 21 (.s 6 15) (.s 1 21) (.n 78
  (.s 2 78) (.s 5 73) (.g 21 21 4))) (.s 7 73) (.g 4 4 8)) (.g 4 33 4)) (.s 7 15) (.g 4 15 8)) (.s
  11 11) (.g 4 11 8)) (.g 22 33 4))) (.s 7 35) (.g 12 35 4))) (.g 4 7 8)) (.s 5 9) (.g 14 37 4))
  (.g 9 46 4)))) (.s 3 39) (.g 8 39 4)) (.s 5 5) (.g 10 37 4))) (.s 5 81) (.g 8 37 4))) (.s 42 48)
  (.g 4 8 4)) (.g 8 46 4)) (.g 4 46 4)

def tree11_93_20 : Tree :=
  .n 39 (.n 82 (.s 39 43) (.n 83 (.s 39 44) (.s 1 82) (.n 41 (.s 2 39) (.s 41 41) (.n 6 (.n 10 (.n
  81 (.n 85 (.n 79 (.s 2 79) (.s 3 79) (.n 91 (.s 6 85) (.s 3 88) (.n 11 (.n 9 (.s 2 9) (.n 13 (.s
  2 11) (.n 14 (.n 12 (.s 2 10) (.s 1 12) (.n 16 (.s 2 14) (.s 3 13) (.n 22 (.s 11 11) (.s 9 13)
  (.n 21 (.s 10 11) (.n 29 (.s 10 29) (.n 33 (.s 6 33) (.n 70 (.s 11 70) (.n 62 (.n 35 (.n 27 (.s
  27 35) (.n 48 (.s 14 48) (.s 21 27) (.g 4 8 4)) (.g 16 27 4)) (.s 35 35) (.g 8 35 4)) (.s 29 33)
  (.g 4 22 4)) (.g 12 22 4)) (.g 22 33 4)) (.g 22 29 4)) (.g 21 22 4))))) (.s 1 13) (.g 14 41 4))
  (.g 13 42 4)) (.g 9 42 4)) (.n 14 (.n 12 (.s 2 10) (.s 1 11) (.n 16 (.s 2 14) (.s 5 11) (.n 22
  (.s 22 22) (.s 11 11) (.n 25 (.s 14 25) (.n 29 (.s 10 29) (.n 33 (.s 6 33) (.n 62 (.n 66 (.n 27
  (.s 27 39) (.n 52 (.s 10 52) (.s 25 27) (.g 4 12 4)) (.g 16 27 4)) (.s 33 33) (.g 8 22 4)) (.s
  29 33) (.g 4 22 4)) (.g 22 33 4)) (.g 22 29 4)) (.g 22 25 4))))) (.s 3 11) (.g 14 41 4)) (.g 4
  11 8)))) (.s 1 85) (.g 8 41 4)) (.s 1 81) (.g 4 41 4)) (.s 5 5) (.g 10 41 4)) (.s 1 5) (.g 6 41
  4)))) (.g 4 42 4)) (.n 47 (.n 49 (.s 2 47) (.s 39 49) (.n 89 (.n 93 (.n 91 (.s 2 89) (.s 3 88)
  (.n 6 (.n 38 (.s 6 38) (.s 1 38) (.n 78 (.n 11 (.s 11 78) (.n 15 (.s 15 78) (.n 84 (.s 6 78) (.n
  83 (.s 6 83) (.s 1 83) (.n 12 (.s 6 6) (.s 1 11) (.n 35 (.s 35 43) (.n 51 (.n 7 (.s 7 44) (.n 22
  (.s 22 22) (.s 7 15) (.n 50 (.s 6 44) (.s 11 39) (.n 10 (.n 33 (.s 10 33) (.n 48 (.n 66 (.n 56
  (.s 10 56) (.n 41 (.s 2 41) (.s 15 41) (.n 14 (.n 29 (.s 14 29) (.n 62 (.s 14 48) (.s 29 33) (.g
  4 22 4)) (.g 22 29 4)) (.s 1 14) (.g 14 41 4))) (.g 8 12 4)) (.s 33 33) (.g 8 22 4)) (.s 15 33)
  (.g 4 8 4)) (.g 22 33 4)) (.s 1 10) (.g 4 10 4)))) (.g 8 12 7)) (.s 35 51) (.g 4 51 4)) (.g 12
  35 4)))) (.g 4 8 8)) (.g 4 15 8)) (.g 4 11 8)) (.s 39 39) (.g 4 38 4))) (.s 1 5) (.g 6 49 4)))
  (.s 5 88) (.g 8 49 4)) (.s 1 88) (.g 4 49 4))) (.s 39 47) (.g 4 47 4)) (.n 83 (.n 81 (.s 2 81)
  (.s 5 81) (.n 6 (.n 12 (.s 6 6) (.n 7 (.n 9 (.s 2 7) (.s 3 9) (.g 9 42 4)) (.s 5 7) (.g 7 8 8))
  (.g 12 39 4)) (.s 1 5) (.g 6 39 4))) (.s 3 83) (.g 8 39 4))

def tree11_93_21 : Tree :=
  .n 43 (.n 86 (.s 43 43) (.n 87 (.s 43 44) (.s 1 86) tree11_93_20) (.g 8 42 4)) (.n 48 (.n 86 (.n
  84 (.s 2 84) (.n 46 (.s 2 44) (.s 3 43) (.n 6 (.n 80 (.s 6 80) (.n 38 (.s 6 38) (.s 5 38) (.n 37
  (.n 81 (.s 37 44) (.s 1 80) (.n 41 (.n 85 (.s 37 48) (.s 1 84) (.n 45 (.s 41 45) (.s 43 45) (.g
  4 45 4))) (.s 41 43) (.g 4 41 4))) (.s 37 43) (.n 77 (.n 81 (.n 75 (.s 2 75) (.s 5 75) (.n 83
  (.s 2 81) (.s 1 83) (.n 10 (.n 9 (.s 9 77) (.n 52 (.n 87 (.s 6 81) (.s 1 87) (.n 14 (.n 7 (.s 7
  7) (.n 91 (.s 10 81) (.s 3 88) (.n 18 (.n 34 (.s 10 34) (.s 9 34) (.n 16 (.s 2 14) (.s 7 9) (.n
  68 (.s 18 68) (.n 25 (.s 25 52) (.s 25 43) (.n 65 (.n 22 (.s 22 22) (.n 13 (.s 13 52) (.s 9 13)
  (.g 13 34 4)) (.g 22 25 4)) (.s 3 65) (.g 4 25 4))) (.g 16 16 4)))) (.s 9 9) (.g 18 37 4))) (.g
  4 8 7)) (.s 5 9) (.g 14 37 4))) (.s 9 43) (.g 8 8 4)) (.g 9 38 4)) (.s 5 5) (.g 10 37 4)))) (.s
  1 80) (.g 8 37 4)) (.s 3 77) (.g 4 37 4)))) (.g 4 4 8)) (.s 1 5) (.g 4 6 4))) (.g 4 8 8)) (.s 43
  43) (.g 8 42 4)) (.s 5 43) (.g 4 8 4)) (.n 83 (.n 87 (.n 85 (.s 2 83) (.s 3 85) (.n 6 (.n 89 (.s
  2 87) (.s 1 88) (.n 10 (.n 93 (.s 6 87) (.s 5 88) (.n 35 (.n 45 (.s 10 35) (.n 48 (.s 35 48) (.s
  3 45) (.g 4 8 4)) (.g 4 45 4)) (.n 53 (.n 9 (.s 9 44) (.n 14 (.n 30 (.s 14 30) (.s 5 30) (.n 70
  (.n 13 (.s 13 70) (.n 17 (.s 17 53) (.n 12 (.s 2 10) (.s 1 12) (.n 56 (.s 14 56) (.n 16 (.s 2
  14) (.s 1 16) (.n 68 (.s 2 68) (.n 33 (.n 19 (.s 14 19) (.n 37 (.s 33 37) (.s 19 37) (.g 12 37
  4)) (.g 19 30 4)) (.s 33 35) (.g 16 33 4)) (.g 16 16 4))) (.g 8 12 4))) (.g 4 17 8)) (.g 4 13
  8)) (.s 35 35) (.g 4 30 4))) (.s 5 9) (.g 14 43 4)) (.g 4 9 8)) (.s 35 53) (.g 4 53 4)) (.n 22
  (.s 22 22) (.n 11 (.n 17 (.s 6 11) (.s 5 17) (.g 4 17 8)) (.s 11 11) (.g 11 42 4)) (.g 22 35
  4)))) (.s 5 5) (.g 10 43 4))) (.s 1 5) (.g 6 43 4))) (.s 1 87) (.g 8 43 4)) (.s 5 83) (.g 4 43
  4))

def tree11_93_22 : Tree :=
  .n 3 (.n 6 (.s 3 3) (.s 1 5) (.n 46 (.s 2 44) (.n 63 (.n 66 (.s 3 63) (.n 61 (.s 2 61) (.s 5 61)
  (.n 65 (.s 2 63) (.s 1 65) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 21 25) (.g 4 25 4)) (.g
  4 21 4)) (.s 23 23) (.g 6 23 4)))) (.g 6 6 6)) (.n 62 (.n 64 (.s 2 62) (.s 1 63) (.g 4 6 6)) (.s
  1 62) (.g 4 4 6)) (.n 23 (.n 21 (.s 2 21) (.n 25 (.s 2 23) (.s 21 25) (.n 67 (.s 23 44) (.s 21
  46) (.g 6 25 4))) (.g 6 21 4)) (.s 23 23) (.g 4 23 4))) (.g 4 6 4))) (.n 88 (.s 44 44) (.n 42
  (.s 2 42) (.n 46 (.s 2 44) (.s 42 46) (.n 6 (.n 8 (.s 2 6) (.s 3 5) (.n 84 tree11_93_19 (.s 42
  42) (.g 4 8 8))) (.s 1 5) (.g 4 6 4))) (.n 8 (.n 6 (.s 2 6) (.s 1 5) (.n 46 (.s 2 44) (.n 10 (.s
  2 8) (.s 5 5) (.n 52 (.s 8 44) (.n 36 (.s 8 36) (.s 36 52) (.n 41 (.n 82 (.s 41 41) (.n 43 (.s 2
  41) (.s 3 43) (.n 85 (.s 41 44) (.s 3 82) (.g 6 43 4))) (.g 4 42 4)) (.s 5 41) (.n 83 (.n 81 (.s
  2 81) (.n 76 (.n 78 (.s 2 76) (.s 3 78) (.g 6 36 4)) (.s 5 76) (.g 4 36 4)) (.g 4 41 4)) (.s 5
  83) (.g 6 41 4)))) (.g 6 10 4))) (.g 4 6 4))) (.s 3 5) tree11_93_21)) (.n 8 (.n 6 (.s 2 6) (.s 1
  5) (.n 10 (.s 2 8) (.s 5 5) (.n 52 (.s 8 44) (.n 26 (.n 24 (.s 2 24) (.n 28 (.s 2 26) (.s 24 28)
  (.g 6 28 6)) (.g 10 24 6)) (.s 26 26) (.g 26 26 4)) (.g 6 10 4)))) (.s 3 5) (.g 8 8 8))) (.n 42
  (.s 2 42) (.n 43 (.n 41 (.s 2 41) (.s 1 41) (.n 10 (.n 33 (.s 10 33) (.n 34 (.s 10 34) (.s 1 33)
  (.g 3 4 3)) (.g 3 3 3)) (.s 5 5) (.g 4 10 3))) (.s 1 42) (.g 3 4 4)) (.g 3 3 4))

def tree11_93_23 : Tree :=
  .n 33 (.n 11 (.s 11 33) (.n 22 (.s 22 22) (.s 11 11) (.n 35 (.s 2 33) (.n 46 (.s 2 44) (.s 11
  35) (.n 77 (.s 33 44) (.n 86 (.n 53 (.s 33 53) (.n 62 (.n 42 (.s 2 42) (.s 11 42) (.n 29 (.s 29
  33) (.n 6 (.n 38 (.s 6 38) (.s 9 29) (.g 1 1 4)) (.s 6 29) (.g 4 6 4)) (.g 4 29 1))) (.s 9 53)
  (.g 4 22 4)) (.g 22 22 1)) (.s 9 77) (.g 4 46 4)) (.g 22 46 1))) (.g 4 22 1))) (.g 1 1 1)) (.n
  42 (.s 2 42) (.s 9 33) (.n 6 (.n 3 (.s 3 3) (.n 38 (.s 6 38) (.n 5 (.n 41 (.n 11 (.s 5 6) (.n 82
  (.s 41 41) (.n 14 (.n 79 (.n 93 (.s 14 79) (.s 11 82) (.g 42 42 1)) (.s 3 79) (.g 1 42 4)) (.s 3
  11) (.g 1 4 1)) (.g 4 42 4)) (.g 1 1 1)) (.s 3 38) (.g 1 4 4)) (.s 5 33) (.g 1 5 4)) (.g 1 1 4))
  (.g 3 3 4)) (.n 3 (.n 5 (.s 2 3) (.n 11 (.n 14 (.s 3 11) (.s 5 9) (.g 1 4 1)) (.s 5 6) (.g 1 1
  1)) (.g 1 5 4)) (.s 3 3) (.g 3 3 4)) (.n 46 (.s 2 44) (.n 55 (.n 11 (.s 11 44) (.n 57 (.s 2 55)
  (.s 11 46) (.g 6 42 1)) (.g 1 1 1)) (.s 9 46) (.g 4 42 1)) (.g 4 6 4)))) (.n 46 (.s 2 44) (.n 23
  (.n 3 (.n 20 (.s 3 20) (.n 11 (.n 12 (.s 11 12) (.n 14 (.s 3 11) (.n 26 (.s 3 23) (.s 12 14) (.n
  66 (.n 88 (.s 44 44) (.n 68 (.s 2 66) (.s 20 68) (.g 26 33 1)) (.g 26 26 4)) (.s 20 46) (.g 4 26
  4))) (.g 1 4 1)) (.g 12 12 1)) (.s 9 11) (.g 1 1 1)) (.g 4 20 1)) (.n 12 (.n 11 (.s 11 12) (.n
  14 (.s 2 12) (.s 3 11) (.g 1 4 1)) (.g 1 1 1)) (.s 3 9) (.g 12 12 1)) (.g 3 3 3)) (.s 23 23) (.g
  1 23 1)) (.g 4 33 1))

def tree11_93_24 : Tree :=
  .n 1 (.s 1 1) (.n 5 (.n 3 (.s 2 3) (.n 49 (.s 5 44) (.n 46 (.s 2 44) (.s 3 46) (.n 6 (.n 50 (.s
  6 44) (.s 1 49) (.n 7 (.s 2 5) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 4)) (.g 7 7 4))) (.s 3 3) (.g 4
  6 4))) tree11_93_18) (.n 42 (.s 2 42) (.n 43 (.n 41 (.s 2 41) (.s 1 41) (.n 7 (.s 2 5) (.n 10
  (.s 5 5) (.n 11 (.n 49 (.s 5 44) (.s 7 42) (.n 9 (.s 2 9) (.s 1 9) (.g 4 9 4))) (.s 1 10) (.g 3
  11 3)) (.g 4 10 3)) (.g 7 7 3))) (.s 1 42) (.g 3 4 4)) (.g 3 3 4))) tree11_93_22 (.n 46 (.s 2
  44) (.n 45 (.n 47 (.s 2 45) (.s 1 46) (.n 88 (.s 44 44) (.n 87 (.n 42 (.s 2 42) (.s 42 46) (.n
  89 (.s 2 87) (.s 1 88) (.n 22 (.s 22 22) (.n 11 (.n 9 (.s 2 9) (.n 55 (.s 11 44) (.s 9 46) (.g 5
  5 5)) (.g 4 4 9)) (.s 11 11) (.g 11 42 4)) (.g 22 22 5)))) (.s 1 87) (.g 4 47 4)) (.g 5 47 4)))
  (.s 1 45) (.g 4 5 4)) (.g 5 5 4))) (.n 9 (.n 11 (.s 2 9) (.n 22 (.s 22 22) (.s 11 11) (.n 35 (.s
  9 35) (.n 53 (.s 9 44) (.n 18 (.s 9 9) (.s 18 35) (.n 88 (.s 44 44) (.s 35 53) (.n 7 (.s 2 7)
  (.n 14 (.n 28 (.s 14 14) (.s 7 28) (.g 1 18 1)) (.s 7 7) (.g 1 4 1)) (.g 7 18 7)))) (.g 22 22
  1)) (.g 4 22 1))) (.g 1 1 1)) tree11_93_23 (.n 22 (.s 22 22) (.n 46 (.s 2 44) (.n 11 (.n 3 (.n
  14 (.s 3 11) (.n 41 (.s 3 41) (.n 19 (.n 27 (.n 17 (.s 2 17) (.n 38 (.s 11 27) (.n 8 (.s 3 8)
  (.s 8 14) (.n 21 (.s 2 19) (.s 17 21) (.g 4 8 1))) (.g 1 1 4)) (.g 4 4 1)) (.s 14 27) (.g 9 9
  1)) (.s 19 22) (.g 1 9 1)) (.g 1 4 4)) (.g 1 4 1)) (.n 19 (.n 49 (.n 17 (.s 2 17) (.n 38 (.s 11
  38) (.n 14 (.n 25 (.s 11 14) (.s 3 22) (.n 8 (.s 8 11) (.s 8 38) (.g 8 8 1))) (.s 3 14) (.g 1 4
  1)) (.g 1 1 4)) (.g 4 4 1)) (.s 3 46) (.g 4 9 4)) (.s 3 19) (.g 1 9 1)) (.n 13 (.s 2 11) (.n 33
  (.s 11 33) (.s 13 33) (.g 3 3 3)) (.g 1 3 1))) (.s 11 11) (.g 1 1 1)) (.g 1 9 4)) (.g 4 9 1)))

def tree11_93_25 : Tree :=
  .n 5 (.n 3 (.s 2 3) (.n 10 (.s 5 5) (.n 6 (.n 9 (.n 83 (.s 2 83) (.s 3 83) (.n 7 (.s 2 5) (.s 3
  7) (.n 20 (.n 8 (.s 2 6) (.n 16 (.n 11 (.s 2 9) (.s 1 10) (.n 36 (.s 16 20) (.s 8 36) (.g 11 36
  4))) (.s 8 8) (.g 4 16 7)) (.g 4 7 8)) (.s 10 10) (.g 4 20 7)))) (.s 1 9) (.g 9 42 4)) (.s 3 3)
  (.g 6 45 4)) (.g 10 41 4)) (.g 3 3 4)) (.n 6 (.n 10 (.n 81 (.n 3 (.s 3 3) (.n 47 (.n 49 (.s 2
  47) (.s 5 44) (.n 89 (.n 91 (.s 2 89) (.s 5 86) (.n 8 (.s 2 6) (.s 3 5) (.n 88 (.n 7 (.s 7 81)
  (.n 82 (.s 6 82) (.n 14 (.n 51 (.n 83 (.s 2 81) (.s 1 82) (.n 39 (.n 12 (.s 2 10) (.s 5 7) (.n
  37 (.s 2 37) (.s 7 37) (.n 77 (.n 11 (.s 11 77) (.n 18 (.n 9 (.s 9 9) (.n 35 (.n 38 (.s 38 39)
  (.s 38 44) (.n 17 (.s 17 18) (.n 78 (.s 10 78) (.n 75 (.s 2 75) (.s 3 75) (.n 27 (.n 13 (.s 13
  14) (.n 31 (.n 33 (.s 2 31) (.s 11 33) (.n 22 (.n 73 (.s 22 51) (.s 5 73) (.g 4 33 4)) (.s 5 17)
  (.g 22 33 4))) (.s 13 31) (.g 8 31 4)) (.g 13 38 4)) (.s 17 27) (.g 12 27 4))) (.g 4 38 4)) (.g
  17 38 4))) (.s 9 35) (.g 12 35 4)) (.g 4 9 4)) (.s 7 11) (.g 18 37 4)) (.g 4 11 8)) (.s 5 77)
  (.g 4 37 4)))) (.s 5 39) (.g 8 39 4))) (.s 7 44) (.g 4 51 4)) (.s 7 7) (.g 14 41 4)) (.g 4 42
  4)) (.g 7 8 8)) (.s 44 44) (.g 8 8 8)))) (.s 3 86) (.g 4 49 4))) (.s 3 44) (.g 4 47 4)) (.g 3 3
  4)) (.s 5 81) (.g 4 41 4)) (.s 5 5) (.g 10 41 4)) (.s 1 5) (.g 6 45 4)) (.g 4 5 4)

def tree11_93_26 : Tree :=
  .n 8 (.n 3 (.n 5 (.s 2 3) (.n 6 (.s 2 6) (.s 1 5) (.n 16 (.s 8 8) (.n 28 (.n 25 (.s 3 25) (.n 26
  (.s 2 26) (.s 1 25) (.g 6 26 6)) (.g 25 25 4)) (.s 16 28) (.g 4 28 6)) (.g 16 16 6))) (.g 4 5
  4)) (.n 6 (.s 2 6) (.s 3 3) (.n 16 (.s 8 8) (.n 28 (.n 26 (.s 2 26) (.n 25 (.n 15 (.s 15 28) (.s
  1 15) (.n 17 (.s 8 17) (.s 1 16) (.g 15 17 6))) (.s 1 25) (.g 25 25 4)) (.g 6 26 6)) (.s 16 28)
  (.g 4 28 6)) (.g 16 16 6))) (.n 6 (.s 2 6) (.n 5 (.n 7 (.s 2 5) (.s 1 6) (.g 7 7 3)) (.s 1 5)
  (.g 4 5 4)) (.g 3 6 4))) (.n 9 (.n 7 (.s 2 7) (.s 1 7) (.n 16 (.n 25 (.s 9 16) (.n 19 (.n 50 (.n
  3 (.s 3 16) (.n 52 (.s 2 50) (.s 8 44) (.n 17 (.s 2 17) (.s 8 17) (.n 6 (.n 12 (.s 6 6) (.n 69
  (.s 19 50) (.s 25 44) (.n 11 (.s 2 9) (.s 1 11) (.n 22 (.s 6 16) (.s 3 22) (.g 11 22 4)))) (.g 4
  12 4)) (.s 3 3) (.g 6 17 7)))) (.g 7 7 3)) (.s 25 25) (.g 7 7 4)) (.s 19 25) (.g 4 19 7)) (.g 25
  25 4)) (.s 8 8) (.g 7 16 7))) (.s 1 8) (.g 9 41 4)) (.n 88 (.n 14 (.n 7 (.s 7 7) (.n 6 (.n 37
  (.s 6 37) (.s 7 37) (.n 19 (.n 5 (.s 5 14) (.n 13 (.s 6 13) (.n 25 (.s 6 19) (.n 10 (.n 12 (.s 2
  10) (.s 1 12) (.n 38 (.s 19 19) (.s 13 25) (.g 12 38 4))) (.s 5 5) (.g 4 10 8)) (.g 25 25 4))
  (.g 13 37 4)) (.g 4 5 4)) (.n 25 (.n 12 (.s 2 12) (.s 7 12) (.n 38 (.n 13 (.s 13 25) (.n 81 (.s
  38 43) (.n 20 (.s 6 14) (.s 1 19) (.n 68 (.s 25 43) (.s 13 68) (.g 12 20 4))) (.g 4 41 4)) (.g
  13 37 4)) (.s 19 19) (.g 12 38 4))) (.s 19 25) (.g 25 25 4)) (.n 74 (.s 14 74) (.n 81 (.n 67 (.s
  14 67) (.s 7 67) (.n 3 (.s 3 3) (.n 12 (.s 2 12) (.n 10 (.n 5 (.s 5 5) (.s 5 7) (.g 4 5 4)) (.s
  3 7) (.g 4 10 8)) (.g 12 19 4)) (.g 3 37 3))) (.s 7 74) (.g 4 41 4)) (.g 19 19 4)))) (.s 1 6)
  (.g 6 8 8)) (.g 7 7 8)) (.n 7 (.n 5 (.s 2 5) (.n 9 (.s 2 7) (.s 5 9) (.g 9 41 4)) (.g 4 5 4))
  (.s 7 7) (.g 7 7 8)) (.n 90 (.s 2 88) (.n 46 (.n 89 (.s 43 46) (.s 1 89) (.g 8 45 4)) (.s 44 46)
  (.g 4 46 4)) (.g 4 14 8))) (.s 44 44) (.g 8 8 8))

def tree11_93_27 : Tree :=
  .n 10 (.n 74 (.s 10 64) (.n 54 (.s 10 54) (.s 20 54) (.n 5 (.s 5 5) (.n 79 (.n 15 (.s 15 64) (.s
  5 15) (.n 75 (.n 66 (.s 2 64) (.n 69 (.s 10 69) (.s 5 69) (.n 73 (.s 2 73) (.s 1 73) (.n 6 (.n 3
  (.s 3 3) (.n 8 (.s 2 6) (.s 3 5) (.n 25 (.n 63 (.n 88 (.s 25 63) (.s 44 44) (.g 8 8 8)) (.s 3
  63) (.g 8 19 4)) (.s 5 20) (.g 8 25 4))) (.g 3 24 3)) (.s 1 5) (.g 4 15 6)))) (.g 15 15 4)) (.s
  1 74) (.g 15 24 4))) (.s 5 74) (.g 19 24 4)) (.g 4 5 5))) (.g 19 19 4)) (.s 10 10) (.n 6 (.n 70
  (.s 6 64) (.n 50 (.n 56 (.s 6 50) (.n 12 (.s 6 6) (.s 12 44) (.n 52 (.s 2 50) (.n 72 (.s 22 50)
  (.s 20 52) (.g 12 24 4)) (.g 4 12 4))) (.g 10 10 4)) (.s 20 50) (.g 4 10 4)) (.g 10 24 4)) (.n 3
  (.n 50 (.n 5 (.s 2 3) (.s 1 5) (.n 45 (.n 88 (.n 53 (.s 3 50) (.n 54 (.n 73 (.n 51 (.s 3 51) (.n
  70 (.s 3 70) (.n 47 (.s 2 45) (.s 6 47) (.n 7 (.n 52 (.s 2 50) (.s 1 51) (.n 11 (.s 11 11) (.n 9
  (.s 2 7) (.s 9 11) (.n 90 (.s 2 88) (.s 20 70) (.g 4 5 9))) (.g 5 11 4))) (.s 1 6) (.g 4 7 4)))
  (.g 10 24 4)) (.g 5 10 4)) (.s 20 53) (.g 4 24 5)) (.s 1 53) (.g 4 5 5)) (.g 4 4 5)) (.s 44 44)
  (.g 19 24 5)) (.s 1 44) (.g 4 5 4))) (.s 6 44) (.g 4 10 4)) (.s 3 3) (.g 3 4 4)) (.n 62 (.s 2
  62) (.n 61 (.n 3 (.s 3 61) (.n 59 (.s 2 59) (.s 3 59) (.g 4 19 4)) (.g 6 10 3)) (.s 1 61) (.g 6
  19 4)) (.g 4 4 6)))

def tree11_93_28 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.s 12 12) (.n 68 (.n 26 (.n 52 (.s 26 26) (.n 48 (.s 22 26)
  (.s 24 24) (.n 8 (.s 2 6) (.s 8 44) (.g 4 8 4))) (.g 4 12 4)) (.n 52 (.n 70 (.s 2 68) (.s 26 44)
  (.n 30 (.s 22 30) (.n 14 (.n 50 (.s 2 50) (.s 24 26) (.n 7 (.s 7 7) (.n 10 (.n 17 (.n 5 (.s 5 5)
  (.n 74 (.s 6 68) (.s 30 44) (.n 19 (.s 2 17) (.s 5 19) (.g 19 19 4))) (.g 5 20 5)) (.s 7 17) (.g
  17 17 4)) (.s 3 7) (.g 4 10 4)) (.g 7 7 4))) (.s 14 30) (.g 14 20 4)) (.g 4 30 4))) (.s 26 26)
  (.g 4 12 4)) (.n 88 (.n 66 (.s 2 66) (.n 74 (.s 6 68) (.n 90 (.s 2 88) (.s 24 66) (.n 50 (.n 28
  (.s 6 22) (.n 52 (.s 2 50) (.s 24 28) (.g 4 12 4)) (.g 26 28 4)) (.s 24 50) (.g 4 50 4))) (.g 12
  26 4)) (.g 4 26 4)) (.s 44 44) (.g 26 26 4))) (.s 24 44) (.g 12 20 4))) (.g 3 4 4)) (.n 3 (.n 5
  (.s 2 3) (.s 1 5) (.n 45 (.n 25 (.s 3 22) (.s 1 24) (.n 90 (.s 45 45) (.n 46 (.n 84 (.n 92 (.s
  46 46) (.n 86 (.s 2 84) (.s 6 86) (.g 25 25 4)) (.g 4 43 5)) (.s 6 84) (.g 5 43 4)) (.s 44 46)
  (.g 5 5 4)) (.g 20 25 5))) (.s 1 44) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 48 (.n 46 (.s 2 46)
  (.n 70 (.s 22 48) (.s 24 46) (.n 12 (.n 10 (.s 2 10) (.n 14 (.s 2 12) (.s 10 14) (.g 14 20 4))
  (.g 6 10 6)) (.s 12 12) (.g 4 12 6))) (.g 4 6 4)) (.s 24 24) (.g 6 6 4))

def tree11_93_29 : Tree :=
  .n 46 (.n 48 (.s 2 46) (.n 52 (.s 6 46) (.n 68 (.s 22 46) (.n 92 (.s 46 46) (.s 44 48) (.n 16
  (.s 6 16) (.s 16 52) (.g 4 16 8))) (.g 8 24 4)) (.g 8 8 4)) (.g 4 8 4)) (.n 90 (.s 2 88) (.s 44
  46) (.n 10 (.n 11 (.s 11 11) (.n 14 (.n 7 (.s 7 7) (.n 12 (.s 2 10) (.s 1 11) (.n 92 (.n 9 (.s 9
  83) (.n 16 (.s 2 14) (.s 5 11) (.n 15 (.n 30 (.s 15 15) (.n 68 (.s 15 68) (.n 60 (.n 38 (.s 22
  38) (.s 30 38) (.g 16 38 4)) (.s 30 30) (.g 4 20 4)) (.g 8 24 4)) (.g 24 30 4)) (.n 30 (.n 52
  (.s 22 30) (.n 60 (.s 30 30) (.n 61 (.s 22 61) (.s 1 60) (.n 53 (.s 30 53) (.s 1 52) (.n 93 (.s
  10 83) (.n 84 (.n 42 (.s 42 42) (.n 21 (.n 27 (.s 6 21) (.s 15 27) (.g 27 27 4)) (.s 21 21) (.g
  4 21 4)) (.g 12 42 4)) (.s 9 84) (.g 24 24 4)) (.g 4 53 4)))) (.g 4 20 4)) (.g 4 12 4)) (.s 15
  15) (.g 24 30 4)) (.n 39 (.n 66 (.s 22 66) (.n 71 (.n 33 (.s 6 33) (.s 11 33) (.n 73 (.s 2 71)
  (.s 7 66) (.g 4 33 4))) (.s 5 66) (.g 15 20 4)) (.g 15 15 4)) (.s 5 39) (.g 15 39 4)))) (.g 9 9
  8)) (.s 46 46) (.g 8 12 8))) (.g 7 20 7)) (.s 3 11) (.g 4 14 8)) (.g 11 43 4)) (.s 5 5) (.g 8 10
  8))) (.n 86 (.s 2 86) (.n 90 (.s 2 88) (.n 87 (.n 81 (.s 2 81) (.s 5 81) (.n 85 (.s 2 83) (.s 1
  85) (.n 89 (.s 2 87) (.s 1 89) (.n 93 (.s 6 87) (.s 3 90) (.n 11 (.s 11 11) (.n 14 (.n 33 (.n 7
  (.s 7 7) (.n 37 (.n 39 (.s 2 37) (.s 5 39) (.n 18 (.n 79 (.n 9 (.s 9 9) (.n 53 (.n 42 (.s 37 42)
  (.s 42 44) (.n 82 (.s 6 82) (.n 35 (.s 2 33) (.s 9 35) (.n 75 (.s 22 53) (.s 7 75) (.g 4 35 4)))
  (.g 4 42 4))) (.s 9 44) (.g 4 53 4)) (.g 4 9 8)) (.s 7 79) (.g 4 39 4)) (.s 7 11) (.g 18 39 4)))
  (.s 7 37) (.g 8 37 4)) (.g 7 46 4)) (.s 11 33) (.g 20 33 4)) (.s 3 11) (.g 14 43 4)) (.g 11 46
  4)))))) (.s 1 86) (.g 8 43 4)) (.g 8 46 4)) (.g 4 46 4))

def tree11_93_30 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 5 (.n 88 (.s 5 83) (.s 44 44) (.n 8 (.s 2 6) (.n 7 (.s 2 5) (.s 1 7) (.n
  45 (.n 47 (.s 2 45) (.s 3 44) (.g 4 7 4)) (.s 1 44) (.g 7 45 4))) (.g 8 8 8))) (.n 8 (.s 2 6)
  (.s 3 5) (.n 88 tree11_93_29 (.s 44 44) (.g 8 8 8))) (.n 61 (.s 22 61) (.n 60 (.n 54 (.s 6 54)
  (.n 53 (.n 55 (.s 2 53) (.s 1 54) (.g 5 5 5)) (.s 1 53) (.g 4 4 5)) (.g 4 5 5)) (.s 1 60) (.g 4
  20 4)) (.g 5 20 4))) (.g 3 4 4)) (.n 3 (.n 80 (.s 3 80) (.n 5 (.s 2 3) (.s 1 5) (.n 74 (.n 61
  (.s 22 61) (.n 76 (.s 2 74) (.n 55 (.n 70 (.n 53 (.s 2 53) (.n 92 (.s 22 70) (.n 54 (.n 46 (.n
  81 (.s 2 81) (.s 1 80) (.n 8 (.s 8 46) (.s 8 53) (.g 4 5 8))) (.s 46 46) (.g 5 5 4)) (.s 1 53)
  (.g 4 5 5)) (.g 4 43 5)) (.g 4 4 5)) (.s 6 70) (.g 5 20 5)) (.s 6 55) (.g 5 5 5)) (.g 20 20 4))
  (.g 5 20 4)) (.s 6 74) (.g 5 24 5))) (.g 20 24 4)) (.s 3 3) (.g 3 4 4)) (.n 85 (.s 2 83) (.n 84
  (.n 82 (.s 2 82) (.n 3 (.n 86 (.s 2 84) (.s 1 85) (.n 25 (.s 3 22) (.n 26 (.n 60 (.n 28 (.s 2
  26) (.n 48 (.s 22 26) (.n 16 (.n 76 (.s 16 60) (.s 28 48) (.g 20 20 4)) (.s 16 28) (.g 16 16 6))
  (.g 6 6 4)) (.g 4 28 6)) (.s 25 60) (.g 4 20 4)) (.s 1 25) (.g 24 26 4)) (.g 25 25 4))) (.s 3
  82) (.g 3 4 4)) (.g 4 24 6)) (.s 1 84) (.g 24 24 4)) (.g 6 43 4))

def tree11_93_31 : Tree :=
  .n 20 (.s 2 20) (.n 24 (.s 2 22) (.s 20 24) (.n 64 (.n 19 (.n 3 (.s 3 19) (.n 83 (.s 19 64) (.n
  84 (.n 21 (.s 2 19) (.s 1 20) (.n 45 (.s 19 45) (.s 1 44) (.n 86 (.s 2 84) (.s 3 83) (.n 82 (.s
  2 82) (.s 1 82) (.n 6 (.n 23 (.n 25 (.s 2 23) (.n 61 (.s 23 61) (.n 5 (.n 7 (.s 2 5) (.n 62 (.s
  2 62) (.s 1 61) (.n 13 (.s 6 13) (.s 7 13) (.g 13 13 4))) (.g 7 43 4)) (.s 5 20) (.g 4 5 4)) (.g
  4 21 4)) (.g 21 25 4)) (.s 3 20) (.g 23 23 4)) (.s 3 3) (.g 4 24 6)))))) (.s 1 83) (.g 24 24 4))
  (.g 4 43 4)) (.g 3 4 4)) (.s 1 19) tree11_93_27) (.s 20 44) (.g 4 24 4))) (.n 24 (.s 2 22)
  tree11_93_28 (.n 83 tree11_93_30 (.n 84 (.n 82 (.s 2 82) (.s 1 82) (.n 42 (.s 42 42) (.n 86 (.s
  2 84) (.s 42 44) (.n 5 (.n 3 (.s 2 3) (.n 7 (.s 2 5) (.n 6 (.n 10 (.s 5 5) (.s 3 7) (.n 8 (.s 2
  6) (.s 1 7) (.g 4 10 8))) (.s 1 6) (.g 4 24 6)) (.g 7 43 4)) (.g 3 4 4)) (.n 6 (.n 3 (.s 3 3)
  (.n 80 (.n 78 (.s 2 78) (.s 5 78) (.n 21 (.n 23 (.s 2 21) (.n 46 (.n 60 (.n 25 (.s 21 25) (.n 30
  (.s 30 30) (.s 5 25) (.g 20 30 4)) (.g 25 25 4)) (.s 23 60) (.g 4 20 4)) (.s 23 23) (.g 4 46 4))
  (.g 23 23 4)) (.s 21 21) (.g 21 21 4))) (.s 3 80) (.g 20 24 4)) (.g 3 4 4)) (.s 1 5) (.g 4 24
  6)) (.n 21 (.n 23 (.s 2 21) (.n 46 (.n 60 (.n 30 (.s 30 30) (.n 7 (.n 53 (.s 7 46) (.s 23 30)
  (.g 4 4 5)) (.s 7 23) (.g 7 43 4)) (.g 20 30 4)) (.s 23 60) (.g 4 20 4)) (.s 23 23) (.g 4 46 4))
  (.g 23 23 4)) (.s 21 21) (.g 20 21 5)))) (.g 4 42 4))) (.s 1 83) (.g 24 24 4)) (.g 4 43 4)))

def tree11_93_32 : Tree :=
  .n 82 (.n 80 (.s 2 80) (.n 6 (.s 6 82) (.s 1 5) (.n 85 (.n 3 (.s 3 82) (.n 83 (.s 2 83) (.s 3
  80) (.g 4 43 4)) (.g 3 4 4)) (.s 5 80) (.g 6 43 4))) (.g 22 22 4)) (.n 83 (.n 81 (.s 2 81) (.s 1
  81) (.n 41 (.n 39 (.s 2 39) (.s 5 39) (.n 6 (.n 3 (.s 3 3) (.n 79 (.n 8 (.s 2 6) (.s 3 5) (.n 47
  (.s 6 41) (.s 3 44) (.n 85 (.s 2 83) (.s 3 82) (.n 10 (.n 9 (.s 9 79) (.n 91 (.n 38 (.s 38 41)
  (.s 38 44) (.n 12 (.s 2 10) (.s 3 9) (.n 86 (.s 2 86) (.n 35 (.s 6 35) (.s 9 35) (.n 14 (.n 93
  (.s 2 91) (.n 7 (.s 7 7) (.s 7 86) (.g 4 7 4)) (.g 22 35 4)) (.s 5 9) (.g 14 35 4))) (.g 12 38
  4)))) (.s 9 82) (.g 8 47 4)) (.g 4 9 8)) (.s 5 5) (.g 10 39 4))))) (.s 3 79) (.g 4 39 4)) (.g 3
  4 4)) (.s 1 5) (.g 6 39 4))) (.s 41 41) (.g 4 41 4))) (.s 1 82) (.g 4 43 4)) (.n 6 (.n 3 (.s 3
  3) (.n 8 (.s 2 6) (.s 3 5) (.n 25 (.n 23 (.s 2 23) (.n 24 (.n 48 (.s 24 24) (.n 26 (.s 2 24) (.s
  3 23) (.n 20 (.n 49 (.s 24 25) (.s 1 48) (.n 10 (.s 10 10) (.s 5 5) (.n 86 (.s 2 86) (.n 90 (.s
  2 88) (.n 87 (.n 89 (.s 2 87) (.s 1 89) (.g 4 49 4)) (.s 1 86) (.g 8 43 4)) (.g 8 10 8)) (.g 4
  10 8)))) (.s 3 20) (.g 20 26 4))) (.g 4 8 4)) (.s 1 23) (.g 22 24 4)) (.g 23 23 4)) (.n 24 (.n
  48 (.s 24 24) (.n 26 (.s 2 24) (.s 1 25) (.n 20 (.n 10 (.s 10 10) (.s 5 5) (.n 50 (.n 86 (.s 2
  86) (.n 38 (.s 38 50) (.s 38 48) (.g 8 38 4)) (.g 4 10 8)) (.s 25 25) (.g 4 10 4))) (.s 5 20)
  (.g 20 26 4))) (.g 4 8 4)) (.s 1 24) (.g 22 24 4)) (.n 86 (.s 2 86) (.n 42 (.n 21 (.s 21 21) (.n
  23 (.n 65 (.s 23 42) (.s 21 44) (.g 4 25 4)) (.s 21 23) (.g 23 23 4)) (.g 21 25 4)) (.s 42 44)
  (.g 4 42 4)) (.g 25 25 4)))) (.g 3 4 4)) (.s 1 5) (.g 6 22 6))

def tree11_93_33 : Tree :=
  .n 88 (.n 5 (.n 3 (.s 2 3) (.n 83 (.s 5 83) (.n 80 (.n 86 (.s 2 86) (.s 3 83) (.n 7 (.s 2 5) (.n
  82 (.s 2 80) (.s 1 82) (.n 6 (.n 8 (.s 2 6) (.s 1 7) (.n 10 (.s 5 5) (.s 3 7) (.g 4 10 8))) (.s
  1 6) (.g 6 22 6))) (.g 7 43 4))) (.s 3 80) (.g 22 22 4)) (.g 4 43 4)) (.g 3 4 4)) tree11_93_32
  (.n 45 (.n 9 (.n 54 (.s 9 45) (.n 53 (.n 55 (.s 2 53) (.s 1 54) (.g 5 5 5)) (.s 1 53) (.g 4 4
  5)) (.g 4 5 5)) (.n 53 (.n 55 (.s 2 53) (.n 46 (.n 92 (.s 46 46) (.n 8 (.s 8 45) (.s 1 8) (.n 48
  (.s 2 46) (.s 44 48) (.g 4 8 4))) (.g 4 43 5)) (.s 9 46) (.g 5 5 4)) (.g 5 5 5)) (.s 9 44) (.g 4
  4 5)) (.n 90 (.s 2 88) (.n 46 (.n 91 (.s 45 46) (.s 1 90) (.g 5 5 9)) (.s 44 46) (.g 5 5 4)) (.g
  4 5 9))) (.s 1 44) (.g 4 5 4))) (.s 44 44) (.n 6 (.n 3 (.s 3 3) (.n 8 (.s 2 6) (.n 9 (.n 7 (.s 2
  7) (.s 1 7) (.n 45 (.n 47 (.s 2 45) (.s 3 44) (.g 4 7 4)) (.s 1 44) (.g 7 45 4))) (.s 1 8) (.g 9
  43 4)) (.g 8 8 8)) (.g 3 4 4)) (.n 3 (.n 5 (.s 2 3) (.s 1 5) (.n 45 (.n 47 (.s 2 45) (.n 48 (.s
  3 45) (.s 1 47) (.g 4 48 4)) (.g 5 47 4)) (.s 1 44) (.g 4 5 4))) (.s 3 3) (.g 3 4 4)) (.n 82 (.n
  80 (.s 2 80) (.n 3 (.n 85 (.s 3 82) (.n 5 (.s 2 3) (.s 5 80) (.n 84 (.s 2 82) (.s 1 84) (.g 5 43
  4))) (.g 6 43 4)) (.n 83 (.n 41 (.s 41 41) (.s 3 41) (.n 81 (.s 2 81) (.s 1 80) (.g 4 41 4)))
  (.s 3 80) (.g 4 43 4)) (.g 3 4 4)) (.g 22 22 4)) (.n 83 (.n 85 (.s 2 83) (.n 3 (.n 80 (.s 3 80)
  (.n 81 (.s 2 81) (.s 1 80) (.n 5 (.s 2 3) (.s 5 80) (.g 5 22 6))) (.g 22 22 4)) (.s 3 82) (.g 3
  4 4)) (.g 6 43 4)) (.s 1 82) (.g 4 43 4)) (.g 6 22 6)))

def tree11_93_34 : Tree :=
  .n 11 (.n 22 (.s 11 11) (.s 22 22) (.n 9 (.s 2 9) (.n 35 (.n 53 (.n 18 (.s 18 35) (.s 9 9) (.n
  88 (.s 35 53) (.s 44 44) (.n 51 (.s 2 51) (.n 7 (.n 5 (.s 2 5) (.n 14 (.s 7 7) (.s 5 9) (.g 1 4
  1)) (.g 4 5 1)) (.s 7 44) (.g 7 18 7)) (.g 1 51 4)))) (.s 9 44) (.g 22 22 1)) (.s 9 35) (.g 4 22
  1)) (.g 4 9 1))) (.n 3 (.n 5 (.s 2 3) (.n 6 (.s 3 3) (.s 5 6) (.n 16 (.n 14 (.s 2 14) (.n 19 (.s
  3 16) (.s 5 14) (.g 4 6 1)) (.g 1 4 1)) (.s 5 11) (.g 1 6 1))) (.n 55 (.n 53 (.s 2 53) (.n 42
  (.n 45 (.s 3 42) (.n 6 (.s 3 3) (.n 17 (.n 38 (.s 17 38) (.s 6 38) (.g 1 1 4)) (.s 6 11) (.g 4 4
  1)) (.n 64 (.n 21 (.s 21 21) (.n 66 (.s 2 64) (.s 21 45) (.g 6 6 6)) (.g 6 6 1)) (.s 11 53) (.g
  4 6 6))) (.g 4 5 4)) (.s 11 42) (.g 1 5 4)) (.g 4 4 5)) (.s 11 44) (.g 5 5 5))) (.n 14 (.n 41
  (.n 55 (.s 14 41) (.s 11 44) (.n 6 (.n 8 (.s 2 6) (.s 3 8) (.n 88 (.n 74 (.s 14 74) (.n 77 (.n
  47 (.s 6 41) (.s 3 44) (.n 37 (.n 91 (.s 14 77) (.n 23 (.s 14 23) (.n 17 (.n 34 (.s 17 17) (.s
  11 23) (.g 4 34 1)) (.s 17 74) (.g 4 4 1)) (.g 23 23 1)) (.g 8 47 4)) (.s 37 37) (.g 1 37 1)))
  (.s 3 74) (.g 1 4 8)) (.g 1 1 8)) (.s 44 44) (.g 8 8 8))) (.s 3 3) (.n 16 (.s 2 14) (.n 5 (.n 19
  (.s 5 14) (.s 3 16) (.g 4 6 1)) (.s 5 11) (.g 4 6 5)) (.g 1 6 1)))) (.s 3 41) (.g 1 4 4)) (.s 3
  11) (.g 1 4 1)) (.n 33 (.n 31 (.s 2 31) (.n 13 (.n 42 (.n 15 (.s 2 13) (.n 29 (.s 13 29) (.s 15
  29) (.g 1 1 3)) (.g 3 3 1)) (.s 11 31) (.g 3 3 4)) (.s 13 31) (.g 1 3 1)) (.g 1 3 3)) (.s 11 33)
  (.g 3 3 3))) (.g 1 1 1)

def tree11_93_35 : Tree :=
  .n 64 (.s 10 64) (.n 66 (.n 56 (.s 10 56) (.s 8 56) (.n 1 (.n 5 (.s 1 4) (.n 62 (.s 4 62) (.s 2
  62) (.n 3 (.s 1 3) (.s 2 3) (.n 32 (.n 16 (.s 16 16) (.s 8 8) (.n 13 (.n 59 (.n 23 (.s 10 13)
  (.n 46 (.s 13 46) (.s 23 23) (.g 3 16 3)) (.g 6 23 3)) (.s 5 59) (.g 16 16 3)) (.s 5 8) (.g 13
  16 3))) (.s 32 32) (.g 3 32 3)))) (.g 5 6 5)) (.s 1 1) (.g 1 1 6))) (.s 2 64) (.g 6 6 6)) (.n 5
  (.s 5 5) (.n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 7 (.s 3 4) (.s 2 5) (.n 70 (.s 4 70) (.n 62 (.n 65
  (.s 3 62) (.s 5 65) (.g 1 1 7)) (.s 8 62) (.g 1 7 6)) (.g 1 6 7)))) (.s 2 3) (.n 7 (.n 12 (.n 16
  (.s 4 12) (.s 8 8) (.n 1 (.n 86 (.s 12 74) (.n 13 (.s 1 12) (.s 5 8) (.n 43 (.n 31 (.s 12 31)
  (.n 33 (.s 10 33) (.s 2 31) (.g 3 3 3)) (.g 6 31 3)) (.s 43 43) (.g 3 13 3))) (.g 16 16 6)) (.s
  1 1) (.g 1 6 1))) (.n 17 (.s 7 10) (.s 5 12) (.n 20 (.s 10 10) (.s 8 12) (.g 17 20 3))) (.n 78
  (.s 4 74) (.n 39 (.n 70 (.s 4 70) (.s 8 70) (.n 13 (.n 37 (.s 37 37) (.n 29 (.s 10 29) (.s 8 29)
  (.n 1 (.n 14 (.s 1 13) (.n 73 (.s 1 73) (.s 5 73) (.n 23 (.s 10 13) (.s 14 23) (.g 23 23 3)))
  (.g 14 29 3)) (.s 1 1) (.g 1 1 3))) (.g 6 37 3)) (.s 5 8) (.g 3 13 6))) (.s 39 39) (.g 6 6 3))
  (.g 12 12 6))) (.s 2 5) (.g 3 7 6))) (.g 5 5 6))

def tree11_93_36 : Tree :=
  .n 64 (.n 3 (.n 1 (.s 1 3) (.s 1 1) (.n 16 (.n 19 (.s 3 16) (.n 11 (.n 21 (.s 10 11) (.s 2 19)
  (.g 6 6 1)) (.s 8 11) (.g 1 1 1)) (.g 1 19 6)) (.s 2 14) (.g 1 6 1))) (.n 5 (.s 5 5) (.s 2 3)
  (.n 7 (.n 57 (.s 7 57) (.n 55 (.n 65 (.s 10 55) (.s 8 57) (.g 5 6 6)) (.s 2 55) (.g 5 5 5)) (.g
  6 6 5)) (.s 7 7) (.g 5 6 7))) (.n 60 (.s 4 60) (.n 68 (.s 4 64) (.s 8 60) (.n 7 (.n 11 (.s 4 7)
  (.n 71 (.s 7 64) (.s 11 60) (.n 22 (.n 44 (.s 22 22) (.n 12 (.s 10 12) (.s 2 12) (.n 42 (.s 22
  42) (.s 2 42) (.g 3 12 3))) (.g 3 44 3)) (.s 8 14) (.g 22 22 3))) (.g 3 11 6)) (.s 7 7) (.g 7 7
  6))) (.g 3 3 6))) (.n 66 (.n 56 (.s 10 56) (.s 8 56) (.n 1 (.n 5 (.s 1 4) (.n 62 (.s 4 62) (.s 2
  62) (.n 3 (.s 1 3) (.s 2 3) (.n 32 (.n 36 (.s 4 32) (.n 9 (.s 1 9) (.s 5 9) (.n 38 (.n 16 (.s 16
  16) (.s 2 14) (.n 19 (.s 19 19) (.s 5 14) (.g 16 19 3))) (.s 2 36) (.g 9 38 3))) (.g 3 6 3)) (.s
  32 32) (.g 3 32 3)))) (.g 5 6 5)) (.s 1 1) (.g 1 1 6))) (.s 2 64) (.g 6 6 6)) (.n 1 (.n 5 (.s 1
  4) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n 17 (.s 7 10) (.n 34 (.n 41 (.s 7 34) (.n 33 (.s 1 33) (.s 8
  33) (.g 3 3 3)) (.g 6 41 3)) (.s 17 17) (.g 3 34 3)) (.g 3 17 6)) (.s 2 5) (.g 3 7 6))) (.g 5 5
  6)) (.s 1 1) (.g 1 64 1))

def tree11_93_37 : Tree :=
  .n 41 (.n 47 (.s 6 41) (.n 45 (.s 4 41) (.s 2 45) (.n 82 (.s 41 41) (.n 35 (.s 6 35) (.s 35 47)
  (.n 1 (.n 40 (.s 1 40) (.n 7 (.s 1 6) (.s 2 5) (.n 77 (.n 80 (.n 37 (.s 4 37) (.n 73 (.s 4 73)
  (.n 76 (.s 1 76) (.n 9 (.n 33 (.n 15 (.s 6 9) (.n 42 (.s 1 41) (.s 2 40) (.n 12 (.s 6 6) (.n 39
  (.s 6 33) (.s 2 37) (.n 84 (.s 4 80) (.s 2 82) (.n 14 (.n 22 (.n 18 (.s 4 14) (.n 78 (.s 1 77)
  (.s 2 76) (.n 16 (.s 6 16) (.s 2 16) (.g 16 35 3))) (.g 18 39 3)) (.s 15 22) (.g 22 35 3)) (.s 2
  12) (.g 7 14 7)))) (.g 3 12 3))) (.g 3 15 3)) (.s 33 40) (.g 3 3 3)) (.s 9 73) (.g 9 9 3)) (.g 3
  10 7)) (.g 3 7 7)) (.g 3 7 3)) (.s 2 80) (.g 7 10 7)) (.s 5 77) (.g 7 7 7))) (.g 3 10 3)) (.s 1
  1) (.g 1 35 1))) (.g 10 45 3))) (.g 10 10 3)) (.n 33 (.n 39 (.s 6 33) (.s 2 39) (.n 11 (.n 7 (.s
  4 7) (.s 2 5) (.n 37 (.s 4 33) (.n 44 (.s 11 33) (.n 29 (.s 4 29) (.s 8 29) (.n 85 (.n 22 (.s 11
  11) (.s 22 22) (.n 52 (.s 33 52) (.s 8 44) (.g 3 22 3))) (.s 41 44) (.g 29 29 3))) (.g 7 10 3))
  (.g 3 7 3))) (.n 9 (.n 13 (.s 4 9) (.s 2 11) (.n 1 (.n 43 (.n 47 (.s 4 43) (.n 7 (.s 1 6) (.s 2
  5) (.n 44 (.s 1 43) (.n 49 (.s 6 43) (.s 2 47) (.n 19 (.n 12 (.s 6 6) (.n 53 (.n 52 (.s 1 52)
  (.s 5 47) (.n 82 (.n 83 (.s 1 82) (.n 42 (.s 1 42) (.s 2 42) (.n 72 (.s 19 53) (.s 11 72) (.g 3
  42 3))) (.g 7 49 3)) (.s 41 41) (.g 3 52 3))) (.s 12 41) (.g 13 13 3)) (.g 10 12 3)) (.s 8 11)
  (.g 3 19 3))) (.g 7 10 3))) (.g 10 10 3)) (.s 2 41) (.g 3 13 3)) (.s 1 1) (.g 1 3 1))) (.s 2 9)
  (.g 3 9 3)) (.n 1 (.n 49 (.n 7 (.s 1 6) (.s 2 5) (.n 37 (.s 4 33) (.n 45 (.s 4 45) (.s 8 37) (.g
  7 11 3)) (.g 3 7 3))) (.s 8 41) (.g 11 11 3)) (.s 1 1) (.g 1 1 1)))) (.s 8 33) (.g 3 3 3)) (.n 7
  (.n 11 (.s 4 7) (.n 1 (.s 1 6) (.s 1 1) (.n 13 (.s 6 7) (.s 2 11) (.g 1 3 1))) (.g 3 11 3)) (.s
  2 5) (.g 7 7 3))

def tree11_93_38 : Tree :=
  .n 7 (.s 1 6) (.n 9 (.n 14 (.n 13 (.s 1 13) (.n 18 (.s 4 14) (.n 23 (.s 9 14) (.n 55 (.s 14 55)
  (.n 15 (.s 1 14) (.s 2 13) (.n 3 (.s 1 3) (.n 70 (.s 1 69) (.n 75 (.s 6 69) (.n 20 (.s 6 14) (.s
  2 18) (.n 78 (.s 9 69) (.s 3 75) (.n 28 (.s 14 14) (.n 83 (.s 14 69) (.s 8 75) (.n 17 (.n 11 (.s
  6 11) (.s 2 11) (.n 27 (.n 67 (.n 33 (.s 6 27) (.n 61 (.s 6 61) (.s 28 33) (.g 5 11 5)) (.g 5 33
  5)) (.s 2 65) (.g 11 11 5)) (.s 27 28) (.g 11 27 5))) (.n 19 (.n 38 (.s 19 19) (.s 17 38) (.n 88
  (.s 19 69) (.s 13 75) (.g 5 38 5))) (.s 2 17) (.g 19 19 5)) (.n 16 (.n 21 (.n 72 (.n 85 (.s 16
  69) (.n 25 (.s 4 21) (.s 2 23) (.n 87 (.n 90 (.s 21 69) (.n 27 (.s 6 21) (.s 27 28) (.n 92 (.n
  88 (.s 1 87) (.s 2 88) (.n 26 (.n 36 (.s 36 36) (.s 8 28) (.n 86 (.s 1 86) (.n 91 (.s 1 91) (.n
  93 (.s 1 92) (.s 2 91) (.n 43 (.s 26 43) (.s 43 43) (.g 5 43 5))) (.g 10 36 5)) (.g 5 36 5)))
  (.s 2 26) (.g 17 26 5))) (.s 2 90) (.g 20 27 5))) (.g 20 25 5)) (.s 2 85) (.g 17 25 5))) (.g 20
  20 5)) (.s 2 70) (.g 10 17 5)) (.s 2 21) (.g 17 21 5)) (.s 2 16) (.g 16 17 5)))) (.g 5 28 5))))
  (.g 15 15 5)) (.g 10 15 5)) (.g 3 15 5))) (.g 5 5 5)) (.g 5 23 5)) (.g 10 18 5)) (.g 5 13 5))
  (.s 7 7) (.g 14 14 5)) (.s 2 7) (.g 9 9 5)) (.g 5 5 7)

def tree11_93_39 : Tree :=
  .n 41 (.n 55 (.s 14 41) (.n 82 (.s 41 41) (.s 13 69) (.n 22 (.s 1 21) (.n 32 (.s 11 21) (.n 57
  (.s 16 41) (.s 2 55) (.n 7 (.s 1 6) (.n 63 (.s 14 63) (.s 8 55) (.n 9 (.n 91 (.s 14 77) (.s 22
  69) (.n 23 (.s 9 14) (.s 23 32) (.g 23 23 5))) (.s 2 7) (.g 9 9 5))) (.g 5 7 5))) (.g 5 32 5))
  (.g 15 22 5))) (.g 5 5 5)) (.n 28 (.s 14 14) (.s 13 28) (.n 78 (.s 1 77) (.n 88 (.s 11 77) (.n
  37 (.s 16 21) (.s 37 41) (.n 3 (.s 1 3) (.n 91 (.s 14 77) (.s 3 88) (.n 9 (.n 18 (.s 4 14) (.n
  23 (.s 9 14) (.s 18 23) (.g 23 23 5)) (.g 18 28 5)) (.s 9 69) (.g 9 37 5))) (.g 5 5 3))) (.g 15
  28 5)) (.g 5 28 5))) (.n 3 (.s 1 3) (.n 91 (.s 14 77) (.n 22 (.s 1 21) (.s 22 69) (.n 72 (.n 82
  (.n 89 (.n 75 (.s 14 75) (.n 78 (.s 1 77) (.s 3 75) (.n 7 (.s 1 6) (.n 18 (.s 4 14) (.n 28 (.s
  14 14) (.n 83 (.s 1 82) (.s 8 75) (.n 93 (.s 4 89) (.s 2 91) (.n 20 (.s 1 20) (.s 2 18) (.n 87
  (.n 36 (.s 36 36) (.s 8 28) (.n 12 (.s 1 11) (.n 86 (.s 1 86) (.n 19 (.n 24 (.n 43 (.s 19 24)
  (.s 43 43) (.g 5 43 5)) (.s 12 12) (.g 24 24 5)) (.s 7 12) (.g 19 19 5)) (.g 5 36 5)) (.g 12 36
  5))) (.s 18 69) (.g 20 22 5))))) (.g 5 28 5)) (.g 15 18 5)) (.g 5 10 7))) (.g 15 15 5)) (.s 2
  89) (.g 22 22 5)) (.s 13 69) (.g 15 22 5)) (.s 3 69) (.g 5 22 5))) (.g 5 41 5)) (.g 3 41 3))

def tree11_93_40 : Tree :=
  .n 22 (.s 6 16) (.n 20 (.s 4 16) (.s 2 20) (.n 1 (.n 12 (.s 4 12) (.n 7 (.s 1 6) (.n 15 (.s 1
  15) (.s 7 8) (.n 87 (.n 71 (.s 16 71) (.s 2 69) (.n 81 (.s 6 81) (.s 12 69) (.n 91 (.s 4 87) (.s
  22 69) (.n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9) (.n 31 (.n 14 (.n 23 (.s 9 14) (.n 41 (.n 55 (.s 14
  41) (.n 82 (.s 41 41) (.s 13 69) (.n 32 (.s 1 31) (.s 23 32) (.g 5 32 5))) (.g 5 5 5)) (.s 18
  23) (.g 5 41 5)) (.g 23 23 5)) (.s 2 12) (.n 32 (.s 1 31) (.n 64 (.n 23 (.s 23 64) (.n 55 (.s 9
  55) (.s 23 32) (.g 5 5 5)) (.g 23 23 5)) (.s 32 32) (.g 5 14 5)) (.g 14 32 5))) (.s 13 18) (.g 5
  31 5)) (.g 18 18 5)) (.g 13 13 5)) (.s 2 7) (.g 5 5 9))))) (.n 80 (.n 81 (.s 1 80) (.s 12 69)
  (.n 18 (.n 79 (.s 1 79) (.s 8 79) (.n 14 (.s 4 14) (.s 2 12) (.g 14 20 5))) (.s 18 69) (.g 18 18
  5))) (.s 7 80) (.g 15 20 5)) (.n 32 (.s 16 16) (.n 37 (.n 21 (.s 16 21) (.n 33 (.s 4 33) (.s 12
  21) (.n 9 (.n 3 (.s 1 3) (.n 13 (.s 4 9) (.s 8 13) (.n 29 (.n 91 (.n 25 (.s 4 25) (.s 3 22) (.n
  90 (.s 1 90) (.s 21 69) (.g 20 25 5))) (.s 22 69) (.g 13 33 5)) (.s 3 29) (.g 13 29 5))) (.g 3 3
  3)) (.s 2 7) (.g 9 33 5))) (.g 21 21 5)) (.s 32 37) (.g 5 37 5)) (.g 10 32 5)))) (.g 7 7 7)) (.g
  12 20 5)) (.s 1 1) (.g 1 10 1))) (.g 10 22 5)

def tree11_93_41 : Tree :=
  .n 79 (.s 1 79) (.s 2 77) (.n 24 (.n 89 (.s 4 85) (.s 12 77) (.n 74 (.s 1 74) (.s 3 74) (.n 11
  (.n 17 (.s 6 11) (.n 22 (.s 11 11) (.n 19 (.n 29 (.n 34 (.n 60 (.n 39 (.n 55 (.n 25 (.s 1 24)
  (.s 3 22) (.n 30 (.s 1 29) (.s 8 22) (.n 16 (.s 16 39) (.s 8 8) (.n 7 (.s 1 6) (.n 13 (.s 1 13)
  (.n 18 (.s 1 18) (.n 28 (.s 1 28) (.n 66 (.s 1 65) (.n 71 (.s 4 71) (.n 76 (.s 1 75) (.n 81 (.s
  1 80) (.n 86 (.s 1 85) (.n 91 (.s 6 85) (.n 70 (.n 90 (.n 84 (.s 1 84) (.s 2 84) (.n 23 (.s 1
  23) (.n 21 (.s 21 34) (.s 2 21) (.n 82 (.s 11 82) (.n 87 (.s 6 87) (.n 26 (.s 26 29) (.s 2 26)
  (.n 92 (.s 1 92) (.n 33 (.s 1 33) (.s 33 33) (.n 83 (.n 88 .k (.s 2 86) (.g 10 33 5)) (.s 2 81)
  (.g 5 33 5))) (.g 21 26 5))) (.g 21 21 5)) (.g 16 21 5))) (.g 16 23 5))) (.s 13 77) (.g 15 30
  5)) (.s 7 70) (.g 5 20 5)) (.g 16 30 5)) (.g 16 25 5)) (.g 16 20 5)) (.g 15 16 5)) (.g 10 16 5))
  (.g 5 16 5)) (.g 16 28 5)) (.g 16 18 5)) (.g 13 16 5)) (.g 10 16 7))))) (.s 22 55) (.g 5 5 5))
  (.s 17 22) (.g 5 39 5)) (.s 17 60) (.g 5 10 5)) (.s 12 22) (.g 10 34 5)) (.s 12 17) (.g 5 29 5))
  (.s 2 17) (.g 5 19 5)) (.g 22 22 5)) (.g 17 17 5)) (.s 3 8) (.n 33 (.s 9 24) (.n 66 (.s 1 65)
  (.s 33 33) (.g 10 11 5)) (.g 11 33 5))))) (.s 12 12) (.g 10 24 5))

def tree11_93_42 : Tree :=
  .n 81 (.n 65 (.s 16 65) (.n 80 (.s 1 80) (.n 85 (.s 4 81) (.n 90 (.s 9 81) (.n 67 (.s 14 67) (.s
  2 65) (.n 11 (.n 27 (.s 11 16) (.n 82 (.s 1 81) (.s 2 80) (.n 32 (.s 16 16) (.n 87 (.s 6 81) (.s
  2 85) (.n 92 (.s 1 92) (.s 2 90) (.n 33 (.s 14 19) (.s 32 33) (.n 83 (.n 13 (.s 1 13) (.n 21 (.n
  42 (.s 21 21) (.n 55 (.n 84 (.s 1 83) (.s 42 42) (.n 34 (.s 21 34) (.s 2 32) (.g 5 34 5))) (.s
  13 42) (.g 5 5 5)) (.g 5 42 5)) (.s 8 13) (.g 21 21 5)) (.n 29 (.n 34 (.n 63 (.s 29 34) (.s 2
  63) (.g 5 13 5)) (.s 2 32) (.g 13 34 5)) (.s 2 27) (.g 13 29 5))) (.s 2 83) (.g 5 33 5))))) (.g
  5 32 5))) (.g 5 27 5)) (.s 3 8) (.g 11 11 5))) (.g 15 30 5)) (.g 10 30 5)) (.g 5 30 5)) (.g 5 15
  5)) (.n 79 (.s 14 79) (.s 2 79) (.n 29 (.n 84 (.s 9 84) (.s 3 81) (.n 34 (.n 89 (.s 4 89) (.s 8
  81) (.n 39 (.n 55 (.s 16 39) (.n 73 (.s 34 39) (.s 8 73) (.n 13 (.s 1 13) (.n 78 (.s 39 39) (.s
  3 78) (.n 28 (.s 1 28) (.n 27 (.n 33 (.s 1 33) (.s 22 33) (.n 11 (.s 11 16) (.s 2 11) (.g 11 33
  5))) (.s 27 28) (.g 5 27 5)) (.g 5 28 5))) (.g 13 15 5))) (.g 5 5 5)) (.s 17 22) (.g 5 39 5)))
  (.s 12 22) (.g 5 34 5))) (.s 7 22) (.g 5 29 5))) (.n 11 (.n 18 (.s 1 18) (.n 27 (.s 11 16) (.n
  26 (.n 29 (.n 55 (.s 26 29) (.n 37 (.s 11 26) (.s 18 37) (.n 87 (.s 6 87) (.n 82 (.s 11 82) (.s
  27 55) (.n 32 (.s 6 26) (.s 32 55) (.g 5 32 5))) (.g 5 37 5))) (.g 5 5 5)) (.s 2 27) (.n 79 (.s
  14 79) (.n 89 (.s 4 89) (.n 87 (.s 6 87) (.s 2 87) (.n 13 (.s 1 13) (.n 37 (.s 11 26) (.n 31 (.n
  42 (.s 11 31) (.s 37 42) (.n 92 (.s 1 92) (.s 3 89) (.g 5 42 5))) (.s 13 18) (.g 5 31 5)) (.g 5
  37 5)) (.g 13 29 5))) (.g 15 29 5)) (.g 5 29 5))) (.s 8 18) (.g 10 26 5)) (.g 5 27 5)) (.g 18 18
  5)) (.s 3 8) (.g 11 25 5))

def tree11_93_43 : Tree :=
  .n 77 (.n 16 (.s 16 77) (.s 8 8) (.n 71 (.s 6 71) (.n 76 (.s 1 76) (.n 81 (.s 4 77) (.n 63 (.s
  14 63) (.s 8 63) (.n 13 (.s 1 13) (.n 68 (.s 9 68) (.s 3 68) (.n 7 (.s 1 6) (.n 19 (.n 73 (.s 4
  73) (.s 2 71) (.n 23 (.s 4 19) (.n 79 (.s 14 79) (.s 2 79) (.n 24 (.n 83 (.s 6 77) (.s 2 81) (.n
  33 (.s 9 24) (.n 66 (.n 60 (.s 6 60) (.n 78 (.s 1 77) (.s 2 76) (.n 84 (.s 9 84) (.s 3 81) (.n
  89 (.s 4 89) (.s 8 81) (.n 25 (.s 1 24) (.s 2 23) (.n 86 (.s 9 77) (.n 38 (.s 14 24) (.s 33 38)
  (.n 88 (.n 22 (.s 22 66) (.n 34 (.n 55 (.n 17 (.s 17 17) (.n 39 (.n 11 (.s 11 55) (.s 2 11) (.n
  27 (.s 27 39) (.s 27 33) (.g 11 27 5))) (.s 17 22) (.g 5 39 5)) (.g 16 17 5)) (.s 22 33) (.g 5 5
  5)) (.s 12 22) (.g 5 34 5)) (.g 16 22 5)) (.s 2 86) (.g 5 38 5))) (.g 16 25 5)))))) (.g 5 10 5))
  (.s 33 33) (.g 5 16 5)) (.g 5 33 5))) (.s 12 12) (.g 10 24 5))) (.g 5 23 5))) (.s 7 12) (.g 5 19
  5)) (.g 7 16 5))) (.g 5 13 5))) (.g 16 20 5)) (.g 15 16 5)) (.g 10 16 5))) (.n 65 (.n 75 (.n 80
  (.n 85 tree11_93_41 (.s 8 77) (.g 20 20 5)) (.s 3 77) (.g 15 20 5)) (.s 2 75) (.g 10 20 5)) (.s
  12 65) (.g 5 15 5)) (.n 16 (.n 7 (.s 1 6) (.n 17 (.s 1 16) (.n 22 (.s 6 16) (.n 19 (.n 25 (.s 6
  19) (.s 3 22) (.n 30 (.s 14 16) (.s 8 22) tree11_93_42)) (.s 2 17) (.g 5 19 5)) (.g 10 22 5))
  (.g 15 17 5)) (.g 7 7 7)) (.s 8 8) (.g 16 16 5))

def tree11_93_44 : Tree :=
  .n 93 tree11_93_43 (.n 85 (.n 81 (.s 4 81) (.s 12 81) (.n 16 (.n 18 (.s 4 14) (.n 26 (.n 91 (.s
  6 85) (.s 2 91) (.n 36 (.n 23 (.s 9 14) (.n 31 (.n 41 (.n 55 (.s 14 41) (.n 32 (.s 1 31) (.s 23
  32) (.n 82 (.s 41 41) (.n 57 (.s 16 41) (.s 2 55) (.n 7 (.s 1 6) (.n 19 (.n 60 (.s 19 41) (.n 67
  (.s 26 41) (.s 7 60) (.n 17 (.s 1 16) (.n 27 (.s 1 26) (.s 27 55) (.n 77 (.s 36 41) (.s 17 60)
  (.g 5 27 5))) (.g 5 17 5))) (.g 5 10 5)) (.s 7 12) (.g 5 19 5)) (.g 5 7 5))) (.g 5 32 5))) (.g 5
  5 5)) (.s 18 23) (.g 5 41 5)) (.s 8 23) (.g 5 31 5)) (.g 23 23 5)) (.s 18 18) (.g 10 36 5))) (.s
  8 18) (.g 10 26 5)) (.g 18 18 5)) (.s 8 8) (.g 16 20 5))) (.s 8 85) (.g 20 20 5)) (.n 24 (.n 7
  (.s 1 6) (.n 28 (.s 4 24) (.n 33 (.s 9 24) (.n 38 (.s 14 24) (.n 19 (.n 43 (.s 19 24) (.n 55 (.n
  30 (.s 6 24) (.s 2 28) (.n 18 (.s 1 18) (.n 31 (.s 24 31) (.s 2 31) (.n 81 (.n 61 (.s 6 55) (.s
  18 43) (.n 11 (.n 26 (.s 26 55) (.s 2 26) (.n 76 (.n 22 (.s 11 11) (.n 65 (.s 11 65) (.s 22 43)
  (.g 5 15 5)) (.g 22 26 5)) (.s 33 43) (.g 5 26 5))) (.s 3 8) (.g 5 11 5))) (.s 38 43) (.g 5 31
  5))) (.g 18 30 5))) (.s 12 43) (.g 5 5 5)) (.g 5 43 5)) (.s 7 12) (.g 5 19 5)) (.g 10 38 5)) (.g
  15 33 5)) (.g 20 28 5)) (.g 10 20 7)) (.s 12 12) (.g 24 24 5))

def tree11_93_45 : Tree :=
  .n 69 (.n 65 (.s 4 65) (.n 63 (.s 6 63) (.s 2 63) (.n 73 (.s 4 69) (.s 8 65) (.n 1 tree11_93_38
  (.s 1 1) (.g 1 63 1)))) (.g 10 10 5)) (.n 77 (.n 71 (.s 6 71) (.s 2 69) (.n 16 (.n 61 (.s 16 61)
  (.s 8 61) (.n 1 (.n 14 (.n 13 (.s 1 13) (.n 11 (.n 21 (.n 15 (.s 1 14) (.s 2 13) tree11_93_39)
  (.s 8 13) (.g 5 21 5)) (.s 2 11) (.g 5 11 5)) (.g 13 13 5)) (.n 7 (.s 1 6) (.s 7 7) (.n 83 (.s 6
  77) (.s 14 69) (.g 10 10 7))) (.n 12 (.s 4 12) (.n 73 (.s 4 73) (.n 65 (.n 64 (.s 1 64) (.n 20
  (.s 4 16) (.s 8 12) (.n 75 (.n 85 (.n 79 (.s 4 75) (.n 32 (.s 16 16) (.s 32 32) (.n 91 (.s 6 85)
  (.s 12 79) (.g 14 32 5))) (.g 14 20 5)) (.s 12 73) (.g 20 20 5)) (.s 2 73) (.g 10 20 5))) (.g 5
  14 5)) (.s 8 65) (.g 10 10 5)) (.g 14 14 5)) (.g 12 14 5))) (.s 1 1) (.g 1 61 1))) (.s 8 8) (.g
  10 16 5))) (.s 8 69) (.n 16 tree11_93_40 (.s 8 8) (.g 16 16 5))) (.n 12 (.s 6 6) (.n 14 (.n 20
  (.s 6 14) (.s 8 12) (.n 1 (.n 3 (.s 1 3) (.n 15 (.s 1 14) (.s 3 12) (.n 9 tree11_93_44 (.s 3 9)
  (.g 9 15 5))) (.n 7 (.s 1 6) (.n 19 (.n 33 (.s 14 19) (.n 21 (.n 35 (.s 14 21) (.s 2 33) (.g 3 5
  3)) (.s 12 21) (.g 21 21 3)) (.g 3 3 3)) (.s 7 12) (.g 5 19 5)) (.g 3 3 7))) (.s 1 1) (.g 1 10
  1))) (.s 2 12) (.g 10 14 5)) (.g 12 12 5))

def tree11_93_46 : Tree :=
  .n 1 (.n 65 (.n 66 (.s 1 65) (.n 74 (.n 64 (.s 1 64) (.s 2 64) (.n 5 (.s 1 4) (.n 78 (.s 4 74)
  (.s 8 70) (.n 3 (.s 1 3) (.s 2 3) (.n 7 (.n 33 (.n 14 (.s 7 7) (.n 40 (.s 7 33) (.n 12 (.n 45
  (.s 12 33) (.s 5 40) (.g 6 45 3)) (.s 2 12) (.g 12 12 6)) (.g 3 10 3)) (.g 10 14 6)) (.s 33 33)
  (.g 3 3 3)) (.s 2 5) (.g 3 7 6)))) (.g 5 5 6))) (.s 8 66) (.g 10 10 6)) (.g 6 6 6)) (.n 5 (.s 1
  4) (.s 5 65) (.n 57 (.n 56 (.s 1 56) (.n 61 (.s 4 57) (.n 64 (.n 69 (.n 58 (.s 1 57) (.s 2 56)
  (.n 3 (.s 1 3) (.n 7 (.s 7 57) (.n 63 (.s 1 63) (.s 2 61) (.n 9 (.n 12 (.s 12 57) (.n 66 (.s 9
  57) (.n 74 (.n 73 (.s 1 73) (.s 3 70) (.n 14 (.n 78 (.s 4 74) (.s 8 70) (.n 28 (.s 14 14) (.s 28
  28) (.g 5 28 5))) (.s 2 12) (.g 14 14 5))) (.s 8 66) (.g 10 10 6)) (.g 6 6 6)) (.g 6 12 5)) (.s
  2 7) (.g 9 9 5))) (.g 6 7 5)) (.g 3 10 5))) (.s 8 61) (.g 5 10 6)) (.s 8 56) (.g 5 5 6)) (.g 6
  10 5)) (.g 5 6 5)) (.s 8 57) (.g 6 6 5))) (.n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 35 (.n 36
  (.s 1 35) (.n 28 (.n 31 (.s 4 31) (.s 5 31) (.n 7 (.s 7 28) (.s 2 5) (.g 7 31 3))) (.s 8 28) (.g
  10 28 3)) (.g 3 6 3)) (.s 35 35) (.g 3 35 3))) (.g 10 10 5))) (.s 1 1) (.n 16 (.n 20 (.s 4 16)
  (.n 12 (.s 4 12) (.s 8 12) (.n 72 (.n 56 (.s 16 56) (.n 76 (.s 4 72) (.s 20 56) (.g 10 12 6))
  (.g 1 1 6)) (.s 2 70) (.g 6 12 6))) (.g 1 10 1)) (.s 8 8) (.g 1 6 1))

def tree11_93_47 : Tree :=
  .n 44 (.n 43 (.s 1 43) (.n 88 (.s 44 44) (.n 52 (.n 86 (.n 83 (.n 34 (.s 4 34) (.s 9 34) (.n 48
  (.s 4 44) (.s 5 43) (.n 18 (.n 79 (.s 4 79) (.s 9 79) (.n 6 (.s 1 6) (.n 26 (.s 18 26) (.n 15
  (.n 13 (.n 90 (.s 4 86) (.s 2 88) (.n 29 (.s 15 29) (.n 93 (.s 7 86) (.s 5 88) (.n 32 (.n 37 (.s
  1 37) (.s 6 37) (.n 67 (.s 15 52) (.n 17 (.s 1 17) (.s 9 17) (.n 61 (.n 60 (.s 1 60) (.n 28 (.s
  4 28) (.s 2 26) (.n 24 (.n 62 (.s 1 61) (.s 2 60) (.n 12 (.s 1 12) (.s 6 6) (.n 23 (.s 1 23) (.s
  6 23) (.g 12 23 3)))) (.s 2 24) (.g 24 28 3))) (.g 3 60 3)) (.s 6 61) (.g 17 17 3))) (.g 3 37
  3))) (.s 6 26) (.g 32 34 3))) (.g 29 34 3))) (.s 13 13) (.g 8 13 3)) (.s 6 9) (.g 3 15 3)) (.g
  26 26 3)) (.g 11 14 6))) (.s 9 9) (.g 3 18 3)))) (.s 5 83) (.g 11 45 3)) (.s 2 86) (.g 14 45 3))
  (.s 9 43) (.g 11 14 3)) (.g 8 8 8)) (.g 8 8 3)) (.n 49 (.n 88 (.n 78 (.s 10 78) (.n 89 (.s 1 88)
  (.n 39 (.s 1 38) (.s 5 39) (.n 6 (.s 1 6) (.n 15 (.n 42 (.s 4 38) (.s 2 42) (.n 12 (.n 53 (.s 4
  49) (.s 9 44) (.n 13 (.s 1 12) (.n 23 (.s 15 23) (.n 55 (.n 43 (.s 12 43) (.n 86 (.n 34 (.s 4
  34) (.s 9 34) (.n 87 (.s 1 86) (.s 2 87) (.n 26 (.s 12 26) (.s 13 13) (.g 26 34 3)))) (.s 43 43)
  (.g 14 45 3)) (.g 8 8 3)) (.s 23 55) (.g 14 14 3)) (.g 3 23 3)) (.g 13 13 3))) (.s 6 6) (.g 3 12
  3))) (.s 6 9) (.g 3 15 3)) (.g 6 6 3))) (.g 3 14 8)) (.g 3 3 8)) (.s 44 44) (.g 8 8 8)) (.s 5
  44) (.g 8 14 3)) (.g 3 14 3)

def tree11_93_48 : Tree :=
  .n 56 (.n 55 (.s 1 55) (.n 57 (.s 1 56) (.s 2 55) (.n 3 (.s 1 3) (.n 6 (.n 58 (.n 7 (.s 1 6) (.n
  10 (.s 4 6) (.s 3 7) (.n 29 (.s 29 29) (.n 60 (.s 4 56) (.n 31 (.n 63 (.n 87 (.s 31 56) (.n 90
  (.n 62 (.s 1 62) (.s 2 60) (.n 9 (.n 12 (.s 6 6) (.n 65 (.s 9 56) (.n 27 (.s 4 27) (.s 2 27) (.n
  77 (.n 30 (.s 1 30) (.s 30 30) (.n 89 (.s 1 89) (.s 2 87) (.n 14 (.s 14 63) (.s 2 12) (.g 14 30
  5)))) (.s 12 65) (.g 5 27 5))) (.g 10 10 5)) (.g 5 12 5)) (.s 2 7) (.g 8 9 5))) (.s 3 87) (.g 8
  10 8)) (.g 5 10 8)) (.s 3 60) (.g 8 10 5)) (.s 2 29) (.g 8 31 5)) (.g 5 10 5)) (.g 10 29 5)))
  (.g 5 7 5)) (.s 3 55) (.g 5 8 5)) (.s 3 3) (.g 6 6 5)) (.n 53 (.n 52 (.s 1 52) (.n 54 (.s 1 53)
  (.s 2 52) (.g 3 54 3)) (.g 5 52 3)) (.s 2 53) (.g 3 5 5)))) (.g 5 5 5)) (.n 58 (.n 54 (.s 4 54)
  (.s 2 54) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 59 (.s 1 58) (.s 3 56) (.n 9 (.n 10 (.s 1 9)
  (.s 3 7) (.n 63 (.n 29 (.s 29 29) (.n 31 (.n 85 (.n 22 (.s 9 22) (.s 7 22) (.n 72 (.s 9 63) (.n
  89 (.s 4 85) (.n 75 (.n 17 (.s 17 58) (.s 17 72) (.g 17 22 5)) (.s 3 72) (.g 8 22 5)) (.g 22 22
  5)) (.g 5 22 5))) (.s 29 56) (.g 5 8 8)) (.s 2 29) (.g 8 31 5)) (.g 10 29 5)) (.s 7 56) (.g 8 10
  5))) (.s 2 7) (.g 5 9 5))) (.g 5 7 8)) (.s 3 3) (.g 6 6 8)) (.g 3 54 3))) (.s 2 56) (.g 5 8 5))
  (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 10 (.s 4 6) (.s 3 7) (.n 55 (.n 61 (.s 6 55) (.n 58 (.n
  63 (.n 29 (.s 29 29) (.n 31 (.n 59 (.s 1 58) (.s 2 59) (.n 9 (.n 64 (.s 1 63) (.s 3 61) (.n 14
  (.n 27 (.s 4 27) (.s 2 27) (.n 12 (.s 6 6) (.n 22 (.s 9 22) (.s 7 22) (.n 17 (.s 14 17) (.s 12
  17) (.g 17 22 5))) (.g 12 27 5))) (.s 7 7) (.g 5 14 5))) (.s 2 7) (.g 5 9 5))) (.s 2 29) (.g 8
  31 5)) (.g 10 29 5)) (.s 2 61) (.g 8 10 5)) (.s 3 58) (.g 5 8 5)) (.g 8 8 5)) (.n 58 (.n 29 (.s
  29 29) (.n 31 (.n 62 (.s 4 58) (.s 7 55) (.n 9 (.n 12 (.s 6 6) (.n 22 (.s 9 22) (.s 7 22) (.n 17
  (.n 89 (.s 31 58) (.n 34 (.s 17 17) (.s 34 55) (.g 5 34 5)) (.g 22 22 5)) (.s 12 17) (.g 17 22
  5))) (.g 5 12 5)) (.s 2 7) (.g 8 9 5))) (.s 2 29) (.g 8 31 5)) (.g 10 29 5)) (.s 3 55) (.g 5 8
  5)) (.g 5 5 5))) (.g 5 7 8)) (.s 3 3) (.g 5 6 5)) (.g 3 8 5))

def tree11_93_49 : Tree :=
  .n 5 (.s 1 4) (.n 3 (.s 1 3) (.s 2 3) (.n 38 (.n 45 (.n 83 (.s 38 45) (.n 88 (.n 43 (.s 43 45)
  (.n 7 (.s 7 38) (.s 2 5) (.n 41 (.s 4 41) (.s 2 41) (.g 7 7 3))) (.g 8 8 3)) (.s 5 83) (.g 8 8
  8)) (.g 3 8 8)) (.n 43 (.n 47 (.s 4 43) (.s 2 45) (.n 10 (.n 33 (.s 10 33) (.n 78 (.n 77 (.s 1
  77) (.n 82 (.s 4 78) (.s 5 77) (.g 8 47 3)) (.g 3 47 3)) (.s 33 45) (.g 3 3 8)) (.g 3 3 3)) (.s
  5 5) (.g 10 10 3))) (.s 2 43) (.g 8 8 3)) (.n 10 (.n 9 (.s 1 9) (.n 11 (.s 1 10) (.s 2 9) (.n 7
  (.n 14 (.s 4 10) (.s 5 9) tree11_93_47) (.s 2 5) (.g 7 11 3))) (.g 9 9 3)) (.s 5 5) (.g 8 10
  3))) (.n 33 (.n 43 (.n 10 (.s 10 33) (.s 5 5) (.n 40 (.n 47 (.s 4 43) (.n 83 (.s 40 43) (.n 45
  (.n 78 (.s 33 45) (.s 5 78) (.g 3 3 8)) (.s 2 45) (.g 8 10 3)) (.g 3 8 8)) (.g 10 10 3)) (.s 2
  38) (.g 3 10 3))) (.s 5 38) (.g 8 8 3)) (.s 5 33) (.g 3 3 3)) (.g 3 8 3))) (.n 84 (.n 85 (.s 1
  84) (.n 88 (.s 4 84) (.n 83 (.s 1 83) (.s 2 83) (.n 3 (.s 1 3) (.s 3 85) (.g 3 8 8))) (.g 8 8
  8)) (.g 5 8 8)) (.n 82 (.n 86 (.s 4 82) (.s 2 84) (.n 3 (.s 1 3) (.n 6 (.n 7 (.s 1 6) (.n 88 (.s
  6 82) (.n 9 (.n 81 (.s 1 81) (.s 3 81) (.n 18 (.s 9 9) (.n 10 (.s 1 9) (.s 3 7) (.n 90 (.n 91
  (.s 1 90) (.s 3 88) (.n 14 (.n 41 (.s 41 41) (.n 23 (.s 9 14) (.s 18 23) (.g 23 23 5)) (.g 5 41
  5)) (.s 7 7) (.g 5 14 8))) (.s 2 88) (.g 8 10 8))) (.g 18 18 5))) (.s 2 7) (.g 5 9 8)) (.g 8 8
  8)) (.g 7 7 8)) (.s 3 3) (.g 6 8 8)) (.n 78 (.s 4 78) (.n 83 (.s 1 82) (.n 6 (.n 80 (.n 7 (.s 1
  6) (.n 40 (.s 40 40) (.n 9 (.n 38 (.n 37 (.s 1 37) (.n 35 (.n 36 (.s 1 35) (.n 81 (.s 1 80) (.s
  2 81) (.n 18 (.s 9 9) (.s 18 18) (.g 18 18 5))) (.g 5 36 5)) (.s 2 35) (.g 3 5 3)) (.g 5 5 3))
  (.s 2 38) (.g 3 8 3)) (.s 2 7) (.g 5 9 8)) (.g 5 8 3)) (.g 7 7 8)) (.s 2 78) (.g 3 5 8)) (.s 6
  78) (.g 6 8 8)) (.g 3 8 8)) (.g 3 3 8)))) (.s 2 82) (.g 5 5 8)) tree11_93_48)

def tree11_93_50 : Tree :=
  .n 12 (.n 7 (.n 11 (.s 4 7) (.n 9 (.s 9 9) (.s 2 9) (.n 19 (.s 7 12) (.n 22 (.s 4 18) (.s 11 11)
  (.n 5 (.s 5 7) (.n 14 (.s 4 14) (.s 5 14) (.n 24 (.s 12 12) (.s 5 19) (.g 1 14 1))) (.g 5 8 1)))
  (.g 1 9 1))) (.g 1 1 1)) (.n 9 (.s 9 9) (.s 2 7) (.n 14 (.s 4 14) (.s 7 7) (.n 24 (.s 12 12) (.n
  26 (.n 31 (.n 22 (.s 4 18) (.s 2 22) (.n 5 (.s 5 26) (.s 2 5) (.g 5 8 1))) (.s 7 24) (.g 8 14
  1)) (.s 2 24) (.g 8 9 1)) (.g 1 14 1)))) (.n 24 (.s 12 12) (.n 22 (.s 4 18) (.s 2 22) (.n 6 (.s
  6 6) (.n 30 (.s 12 18) (.s 6 24) (.n 14 (.s 4 14) (.n 20 (.n 38 (.s 18 20) (.s 14 24) (.g 7 22
  1)) (.s 6 14) (.g 1 20 1)) (.g 7 14 1))) (.g 6 7 1))) (.g 7 8 1))) (.n 14 (.s 4 14) (.s 2 12)
  (.n 24 (.n 6 (.s 6 18) (.s 6 6) (.n 7 (.n 25 (.s 7 18) (.n 31 (.s 7 24) (.n 37 (.n 56 (.n 61 (.s
  24 37) (.n 63 (.s 7 56) (.s 2 61) (.g 1 8 6)) (.g 1 6 6)) (.s 25 31) (.g 1 1 6)) (.s 12 25) (.g
  14 14 1)) (.g 8 14 1)) (.g 8 8 1)) (.n 9 (.s 9 9) (.s 2 7) (.n 19 (.n 23 (.s 4 19) (.n 21 (.n 25
  (.s 4 21) (.s 2 23) (.g 8 8 1)) (.s 2 21) (.g 6 6 1)) (.g 6 8 1)) (.s 7 12) (.g 1 9 1))) (.n 22
  (.s 4 18) (.n 11 (.n 29 (.s 11 18) (.n 17 (.n 31 (.n 62 (.s 31 31) (.n 74 (.n 91 (.s 17 74) (.s
  29 62) (.g 14 14 7)) (.s 12 62) (.g 6 14 6)) (.g 1 7 6)) (.s 2 29) (.g 8 14 1)) (.s 12 17) (.g 1
  7 1)) (.g 6 14 1)) (.s 11 11) (.g 1 1 1)) (.g 6 7 1)))) (.s 12 12) (.g 1 14 1))) (.n 22 (.s 4
  18) (.n 11 (.n 29 (.s 11 18) (.n 7 (.s 4 7) (.s 7 22) (.n 24 (.n 28 (.s 4 24) (.n 20 (.s 4 20)
  (.s 2 20) (.n 30 (.n 36 (.s 18 18) (.n 41 (.s 11 30) (.n 72 (.n 82 (.n 76 (.s 4 72) (.n 78 (.s 4
  78) (.s 2 76) (.g 7 8 7)) (.g 1 12 7)) (.s 41 41) (.g 7 12 7)) (.s 36 36) (.g 1 8 7)) (.g 12 20
  1)) (.g 7 20 1)) (.s 2 28) (.g 1 20 1))) (.g 7 12 1)) (.s 2 22) (.g 7 8 1))) (.g 8 12 1)) (.s 11
  11) (.g 1 1 1)) (.g 1 12 1))

def tree11_93_51 : Tree :=
  .n 13 (.n 9 (.s 4 9) (.s 9 9) (.n 26 (.s 13 13) (.n 7 (.n 11 (.s 4 7) (.n 20 (.s 7 13) (.s 2 18)
  (.n 37 (.n 3 (.s 3 4) (.n 24 (.s 13 24) (.s 2 24) (.n 6 (.s 6 7) (.s 3 3) (.g 6 9 1))) (.g 3 8
  1)) (.s 11 26) (.g 8 20 1))) (.g 1 1 1)) (.n 11 (.n 25 (.n 24 (.s 11 13) (.s 2 24) (.n 14 (.s 11
  14) (.s 7 7) (.g 1 14 1))) (.s 7 18) (.g 8 8 1)) (.s 7 11) (.g 1 1 1)) (.n 24 (.n 11 (.s 11 13)
  (.n 20 (.s 4 20) (.s 2 18) (.n 37 (.s 13 24) (.s 11 26) (.g 8 20 1))) (.g 1 1 1)) (.s 2 24) (.g
  7 8 1))) (.g 8 9 1))) (.n 11 (.n 15 (.s 4 11) (.s 2 13) (.n 5 (.n 9 (.s 4 5) (.s 9 9) (.n 26 (.n
  16 (.s 5 11) (.s 2 16) (.n 6 (.s 5 6) (.n 3 (.n 31 (.s 5 26) (.s 13 18) (.n 7 (.s 3 4) (.s 6 7)
  (.g 7 15 1))) (.s 3 3) (.g 3 3 1)) (.g 1 6 1))) (.s 13 13) (.g 8 9 1))) (.s 5 13) (.g 1 5 1)))
  (.s 2 11) (.g 1 1 1)) (.n 27 (.n 23 (.s 4 23) (.n 25 (.n 21 (.s 4 21) (.s 2 21) (.n 31 (.s 4 27)
  (.n 29 (.s 4 25) (.s 2 29) (.n 46 (.n 19 (.s 19 27) (.n 12 (.n 38 (.n 6 (.s 6 6) (.n 11 (.s 11
  27) (.n 3 (.n 7 (.s 3 4) (.s 7 11) (.g 7 13 1)) (.s 3 3) (.g 1 3 1)) (.g 1 1 1)) (.g 6 6 1)) (.s
  19 19) (.g 8 21 1)) (.s 12 19) (.g 8 12 1)) (.g 1 19 1)) (.s 23 23) (.g 8 29 1))) (.g 1 21 1)))
  (.s 2 23) (.g 8 8 1)) (.g 1 13 1)) (.n 25 (.n 29 (.s 4 25) (.s 2 27) (.n 3 (.n 7 (.s 3 4) (.n 11
  (.n 14 (.s 3 11) (.s 7 7) (.n 36 (.s 11 25) (.s 18 18) (.g 13 14 1))) (.s 7 11) (.g 1 1 1)) (.g
  7 13 1)) (.n 21 (.s 4 21) (.s 3 18) (.n 6 (.n 10 (.s 4 6) (.n 12 (.s 6 6) (.s 2 10) (.g 8 12 1))
  (.g 10 10 1)) (.s 3 3) (.g 6 6 1))) (.g 1 3 1))) (.s 2 25) (.g 8 8 1)) (.n 9 (.n 5 (.s 4 5) (.n
  3 (.n 23 (.n 7 (.s 3 4) (.s 2 5) (.n 20 (.s 3 20) (.s 2 18) (.n 36 (.n 72 (.s 36 36) (.n 74 (.n
  77 (.s 3 74) (.s 5 72) (.g 1 13 7)) (.s 2 72) (.g 1 1 8)) (.g 1 8 7)) (.s 18 18) (.g 7 20 1))))
  (.s 5 18) (.g 1 13 1)) (.s 2 3) (.g 1 3 1)) (.g 5 13 1)) (.s 9 9) (.g 9 9 1)))

def tree11_93_52 : Tree :=
  .n 5 (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 81 (.s 5 81) (.n 3 (.n 47 (.s 3 44) (.n 49 (.s 5 44) (.s
  2 47) (.n 89 (.s 3 86) (.n 91 (.s 5 86) (.s 2 89) (.n 8 (.s 3 5) (.s 2 6) (.n 88 (.s 44 44) (.n
  7 (.n 82 (.n 14 (.s 7 7) (.n 51 (.s 7 44) (.n 83 (.s 1 82) (.s 2 81) (.n 39 (.s 5 39) (.n 12 (.s
  5 7) (.s 2 10) (.n 37 (.s 7 37) (.s 2 37) (.n 77 (.s 5 77) (.n 11 (.n 18 (.s 7 11) (.n 9 (.n 35
  (.s 9 35) (.n 38 (.s 38 44) (.s 38 39) (.n 17 (.n 78 (.n 75 (.s 3 75) (.s 2 75) (.n 27 (.s 17
  27) (.n 13 (.n 31 (.s 13 31) (.n 33 (.s 11 33) (.s 2 31) (.n 22 (.s 5 17) (.n 73 (.s 5 73) (.s
  22 51) (.g 4 33 4)) (.g 22 33 4))) (.g 8 31 4)) (.s 13 14) (.g 13 38 4)) (.g 12 27 4))) (.s 10
  78) (.g 4 38 4)) (.s 17 18) (.g 17 38 4))) (.g 12 35 4)) (.s 9 9) (.g 4 9 4)) (.g 18 37 4)) (.s
  11 77) (.g 4 11 8)) (.g 4 37 4)))) (.g 8 39 4))) (.g 4 51 4)) (.g 14 41 4)) (.s 6 82) (.g 4 42
  4)) (.s 7 81) (.g 7 8 8)) (.g 8 8 8)))) (.g 4 49 4))) (.g 4 47 4)) (.s 3 3) (.g 3 3 4)) (.g 4 41
  4)) (.g 10 41 4)) (.g 6 45 4)) (.n 3 (.n 10 (.n 6 (.s 3 3) (.n 9 (.s 1 9) (.n 83 (.s 3 83) (.s 2
  83) (.n 7 (.s 3 7) (.s 2 5) (.n 8 (.n 12 (.n 20 (.s 8 12) (.n 16 (.s 8 8) (.n 11 (.s 1 10) (.s 2
  9) (.n 36 (.s 8 36) (.s 16 20) (.g 11 36 4))) (.g 4 16 7)) (.g 4 20 7)) (.s 6 6) (.g 12 12 7))
  (.s 2 6) (.g 4 7 8)))) (.g 9 42 4)) (.g 6 45 4)) (.s 5 5) (.g 10 41 4)) (.s 2 3) (.g 3 3 4)) (.g
  4 5 4)

def tree11_93_53 : Tree :=
  .n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 7) (.n 16 (.s 8 8) (.n 25 (.n 19 (.s 19 25) (.n 50 (.s
  25 25) (.n 3 (.n 52 (.s 8 44) (.s 2 50) (.n 17 (.s 8 17) (.s 2 17) (.n 6 (.s 3 3) (.n 12 (.n 69
  (.s 25 44) (.s 19 50) (.n 11 (.s 1 11) (.s 2 9) (.n 22 (.s 3 22) (.s 6 16) (.g 11 22 4)))) (.s 6
  6) (.g 4 12 4)) (.g 6 17 7)))) (.s 3 16) (.g 7 7 3)) (.g 7 7 4)) (.g 4 19 7)) (.s 9 16) (.g 25
  25 4)) (.g 7 16 7))) (.g 9 41 4)) (.n 3 (.n 6 (.s 3 3) (.s 2 6) (.n 16 (.n 28 (.s 16 28) (.n 26
  (.n 25 (.s 1 25) (.n 15 (.s 1 15) (.s 15 28) (.n 17 (.s 1 16) (.s 8 17) (.g 15 17 6))) (.g 25 25
  4)) (.s 2 26) (.g 6 26 6)) (.g 4 28 6)) (.s 8 8) (.g 16 16 6))) (.n 5 (.n 6 (.s 1 5) (.s 2 6)
  (.n 16 (.n 28 (.s 16 28) (.n 25 (.n 26 (.s 1 25) (.s 2 26) (.g 6 26 6)) (.s 3 25) (.g 25 25 4))
  (.g 4 28 6)) (.s 8 8) (.g 16 16 6))) (.s 2 3) (.g 4 5 4)) (.n 6 (.n 5 (.s 1 5) (.n 7 (.s 1 6)
  (.s 2 5) (.g 7 7 3)) (.g 4 5 4)) (.s 2 6) (.g 3 6 4))) (.n 88 (.s 44 44) (.n 14 (.n 7 (.s 7 7)
  (.n 5 (.n 9 (.s 5 9) (.s 2 7) (.g 9 41 4)) (.s 2 5) (.g 4 5 4)) (.g 7 7 8)) (.n 7 (.n 6 (.s 1 6)
  (.n 37 (.s 7 37) (.s 6 37) (.n 19 (.n 25 (.s 19 25) (.n 12 (.s 7 12) (.s 2 12) (.n 38 (.s 19 19)
  (.n 13 (.n 81 (.n 20 (.s 1 19) (.s 6 14) (.n 68 (.s 13 68) (.s 25 43) (.g 12 20 4))) (.s 38 43)
  (.g 4 41 4)) (.s 13 25) (.g 13 37 4)) (.g 12 38 4))) (.g 25 25 4)) (.n 5 (.n 13 (.n 25 (.n 10
  (.s 5 5) (.n 12 (.s 1 12) (.s 2 10) (.n 38 (.s 13 25) (.s 19 19) (.g 12 38 4))) (.g 4 10 8)) (.s
  6 19) (.g 25 25 4)) (.s 6 13) (.g 13 37 4)) (.s 5 14) (.g 4 5 4)) (.n 74 (.n 81 (.s 7 74) (.n 67
  (.s 7 67) (.s 14 67) (.n 3 (.n 12 (.n 10 (.s 3 7) (.n 5 (.s 5 7) (.s 5 5) (.g 4 5 4)) (.g 4 10
  8)) (.s 2 12) (.g 12 19 4)) (.s 3 3) (.g 3 37 3))) (.g 4 41 4)) (.s 14 74) (.g 19 19 4)))) (.g 6
  8 8)) (.s 7 7) (.g 7 7 8)) (.n 90 (.n 46 (.s 44 46) (.n 89 (.s 1 89) (.s 43 46) (.g 8 45 4)) (.g
  4 46 4)) (.s 2 88) (.g 4 14 8))) (.g 8 8 8))

def tree11_93_54 : Tree :=
  .n 10 (.s 10 10) (.n 74 (.n 54 (.s 20 54) (.s 10 54) (.n 5 (.n 79 (.s 5 74) (.n 15 (.s 5 15) (.s
  15 64) (.n 66 (.n 69 (.s 5 69) (.s 10 69) (.n 8 (.s 8 66) (.s 2 8) (.n 25 (.s 5 20) (.n 88 (.s
  44 44) (.n 3 (.n 63 (.s 3 63) (.s 25 63) (.g 8 19 4)) (.s 3 22) (.g 3 24 3)) (.g 8 8 8)) (.g 8
  25 4)))) (.s 2 64) (.g 15 15 4))) (.g 19 24 4)) (.s 5 5) (.g 4 5 5))) (.s 10 64) (.g 19 19 4))
  (.n 6 (.n 3 (.s 3 3) (.n 50 (.s 6 44) (.n 5 (.s 1 5) (.s 2 3) (.n 53 (.n 45 (.s 1 44) (.n 88 (.s
  44 44) (.n 54 (.s 1 53) (.n 73 (.s 20 53) (.n 51 (.n 70 (.n 47 (.s 6 47) (.s 2 45) (.n 7 (.s 1
  6) (.n 52 (.s 1 51) (.s 2 50) (.n 11 (.n 9 (.s 9 11) (.s 2 7) (.n 90 (.s 20 70) (.s 2 88) (.g 4
  5 9))) (.s 11 11) (.g 5 11 4))) (.g 4 7 4))) (.s 3 70) (.g 10 24 4)) (.s 3 51) (.g 5 10 4)) (.g
  4 24 5)) (.g 4 5 5)) (.g 19 24 5)) (.g 4 5 4)) (.s 3 50) (.g 4 4 5))) (.g 4 10 4)) (.g 3 4 4))
  (.n 70 (.n 50 (.s 20 50) (.n 56 (.n 12 (.s 12 44) (.s 6 6) (.n 52 (.n 72 (.s 20 52) (.s 22 50)
  (.g 12 24 4)) (.s 2 50) (.g 4 12 4))) (.s 6 50) (.g 10 10 4)) (.g 4 10 4)) (.s 6 64) (.g 10 24
  4)) (.n 62 (.n 61 (.s 1 61) (.n 3 (.n 59 (.s 3 59) (.s 2 59) (.g 4 19 4)) (.s 3 61) (.g 6 10 3))
  (.g 6 19 4)) (.s 2 62) (.g 4 4 6)))

def tree11_93_55 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 45 (.s 1 44) (.n 25 (.s 1 24) (.s 3 22) (.n 90
  (.n 46 (.s 44 46) (.n 84 (.s 6 84) (.n 92 (.n 86 (.s 6 86) (.s 2 84) (.g 25 25 4)) (.s 46 46)
  (.g 4 43 5)) (.g 5 43 4)) (.g 5 5 4)) (.s 45 45) (.g 20 25 5))) (.g 4 5 4))) (.g 3 4 4)) (.n 3
  (.n 12 (.s 12 12) (.s 6 6) (.n 68 (.s 24 44) (.n 26 (.n 52 (.s 26 26) (.n 70 (.s 26 44) (.s 2
  68) (.n 30 (.n 14 (.s 14 30) (.n 50 (.s 24 26) (.s 2 50) (.n 7 (.n 10 (.s 3 7) (.n 17 (.s 7 17)
  (.n 5 (.n 74 (.s 30 44) (.s 6 68) (.n 19 (.s 5 19) (.s 2 17) (.g 19 19 4))) (.s 5 5) (.g 5 20
  5)) (.g 17 17 4)) (.g 4 10 4)) (.s 7 7) (.g 7 7 4))) (.g 14 20 4)) (.s 22 30) (.g 4 30 4))) (.g
  4 12 4)) (.n 52 (.n 48 (.s 24 24) (.s 22 26) (.n 8 (.s 8 44) (.s 2 6) (.g 4 8 4))) (.s 26 26)
  (.g 4 12 4)) (.n 66 (.n 74 (.n 88 (.s 44 44) (.n 90 (.s 24 66) (.s 2 88) (.n 28 (.n 50 (.s 24
  50) (.n 52 (.s 24 28) (.s 2 50) (.g 4 12 4)) (.g 4 50 4)) (.s 6 22) (.g 26 28 4))) (.g 26 26 4))
  (.s 6 68) (.g 12 26 4)) (.s 2 66) (.g 4 26 4))) (.g 12 20 4))) (.s 3 3) (.g 3 4 4)) (.n 48 (.s
  24 24) (.n 46 (.n 70 (.s 24 46) (.s 22 48) (.n 12 (.s 12 12) (.n 10 (.n 14 (.s 10 14) (.s 2 12)
  (.g 14 20 4)) (.s 2 10) (.g 6 10 6)) (.g 4 12 6))) (.s 2 46) (.g 4 6 4)) (.g 6 6 4))

def tree11_93_56 : Tree :=
  .n 46 (.n 90 (.s 44 46) (.s 2 88) (.n 11 (.n 10 (.s 1 10) (.n 14 (.s 3 11) (.n 7 (.n 12 (.s 1
  11) (.s 2 10) (.n 92 (.s 46 46) (.n 9 (.n 16 (.s 5 11) (.s 2 14) (.n 15 (.n 30 (.s 15 15) (.n 52
  (.n 60 (.n 61 (.s 1 60) (.s 22 61) (.n 53 (.s 1 52) (.s 30 53) (.n 93 (.n 84 (.s 9 84) (.n 42
  (.n 21 (.s 21 21) (.n 27 (.s 15 27) (.s 6 21) (.g 27 27 4)) (.g 4 21 4)) (.s 42 42) (.g 12 42
  4)) (.g 24 24 4)) (.s 10 83) (.g 4 53 4)))) (.s 30 30) (.g 4 20 4)) (.s 22 30) (.g 4 12 4)) (.g
  24 30 4)) (.n 30 (.n 68 (.n 60 (.s 30 30) (.n 38 (.s 30 38) (.s 22 38) (.g 16 38 4)) (.g 4 20
  4)) (.s 15 68) (.g 8 24 4)) (.s 15 15) (.g 24 30 4)) (.n 66 (.n 39 (.s 5 39) (.n 59 (.s 7 59)
  (.n 67 (.s 1 66) (.n 61 (.s 5 61) (.s 2 59) (.n 17 (.n 21 (.n 27 (.s 17 27) (.n 30 (.s 9 21) (.n
  38 (.s 17 21) (.n 68 (.n 69 (.s 1 68) (.s 2 67) (.n 25 (.s 21 25) (.s 2 25) (.g 8 25 4))) (.s 30
  38) (.g 8 24 4)) (.g 16 38 4)) (.g 24 30 4)) (.g 27 27 4)) (.s 21 67) (.g 4 21 4)) (.s 17 22)
  (.g 8 17 4))) (.g 15 16 4)) (.g 8 15 4)) (.g 15 39 4)) (.s 22 66) (.g 15 15 4)))) (.s 9 83) (.g
  9 9 8)) (.g 8 12 8))) (.s 7 7) (.g 7 20 7)) (.g 4 14 8)) (.g 8 10 8)) (.s 11 11) (.g 11 43 4)))
  (.n 48 (.n 52 (.n 68 (.n 92 (.s 44 48) (.s 46 46) (.n 16 (.s 16 52) (.s 6 16) (.g 4 16 8))) (.s
  22 46) (.g 8 24 4)) (.s 6 46) (.g 8 8 4)) (.s 2 46) (.g 4 8 4)) (.n 86 (.n 90 (.n 87 (.s 1 86)
  (.n 81 (.s 5 81) (.s 2 81) (.n 85 (.s 1 85) (.s 2 83) (.n 89 (.s 1 89) (.s 2 87) (.n 93 (.s 3
  90) (.s 6 87) (.n 11 (.n 14 (.s 3 11) (.n 33 (.s 11 33) (.n 7 (.n 37 (.s 7 37) (.n 39 (.s 5 39)
  (.s 2 37) (.n 18 (.s 7 11) (.n 79 (.s 7 79) (.n 9 (.n 53 (.s 9 44) (.n 42 (.s 42 44) (.s 37 42)
  (.n 82 (.n 35 (.s 9 35) (.s 2 33) (.n 75 (.s 7 75) (.s 22 53) (.g 4 35 4))) (.s 6 82) (.g 4 42
  4))) (.g 4 53 4)) (.s 9 9) (.g 4 9 8)) (.g 4 39 4)) (.g 18 39 4))) (.g 8 37 4)) (.s 7 7) (.g 7
  46 4)) (.g 20 33 4)) (.g 14 43 4)) (.s 11 11) (.g 11 46 4)))))) (.g 8 43 4)) (.s 2 88) (.g 8 46
  4)) (.s 2 86) (.g 4 46 4))

def tree11_93_57 : Tree :=
  .n 6 (.n 3 (.s 3 3) (.n 80 (.n 5 (.s 1 5) (.s 2 3) (.n 61 (.n 74 (.s 6 74) (.n 55 (.s 6 55) (.n
  76 (.n 53 (.n 70 (.s 6 70) (.n 54 (.s 1 53) (.n 92 (.n 46 (.s 46 46) (.n 81 (.s 1 80) (.s 2 81)
  (.n 8 (.s 8 53) (.s 8 46) (.g 4 5 8))) (.g 5 5 4)) (.s 22 70) (.g 4 43 5)) (.g 4 5 5)) (.g 5 20
  5)) (.s 2 53) (.g 4 4 5)) (.s 2 74) (.g 20 20 4)) (.g 5 5 5)) (.g 5 24 5)) (.s 22 61) (.g 5 20
  4))) (.s 3 80) (.g 20 24 4)) (.g 3 4 4)) (.n 3 (.n 5 (.n 8 (.s 3 5) (.s 2 6) (.n 88 (.s 44 44)
  tree11_93_56 (.g 8 8 8))) (.n 88 (.s 44 44) (.s 5 83) (.n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2
  5) (.n 74 (.n 77 (.s 3 74) (.s 6 77) (.g 7 7 7)) (.s 9 74) (.g 4 7 7))) (.g 9 43 4)) (.s 2 6)
  (.g 8 8 8))) (.n 61 (.n 60 (.s 1 60) (.n 54 (.n 53 (.s 1 53) (.n 55 (.s 1 54) (.s 2 53) (.g 5 5
  5)) (.g 4 4 5)) (.s 6 54) (.g 4 5 5)) (.g 4 20 4)) (.s 22 61) (.g 5 20 4))) (.s 3 3) (.g 3 4 4))
  (.n 85 (.n 84 (.s 1 84) (.n 82 (.n 3 (.s 3 82) (.n 86 (.s 1 85) (.s 2 84) (.n 25 (.n 26 (.s 1
  25) (.n 60 (.s 25 60) (.n 28 (.n 48 (.n 16 (.s 16 28) (.n 76 (.s 28 48) (.s 16 60) (.g 20 20 4))
  (.g 16 16 6)) (.s 22 26) (.g 6 6 4)) (.s 2 26) (.g 4 28 6)) (.g 4 20 4)) (.g 24 26 4)) (.s 3 22)
  (.g 25 25 4))) (.g 3 4 4)) (.s 2 82) (.g 4 24 6)) (.g 24 24 4)) (.s 2 83) (.g 6 43 4))

def tree11_93_58 : Tree :=
  .n 20 (.n 24 (.s 20 24) (.s 2 22) (.n 64 (.s 20 44) (.n 19 (.s 1 19) (.n 3 (.n 83 (.n 84 (.s 1
  83) (.n 21 (.s 1 20) (.s 2 19) (.n 45 (.s 1 44) (.s 19 45) (.n 86 (.s 3 83) (.s 2 84) (.n 82 (.s
  1 82) (.s 2 82) (.n 6 (.s 3 3) (.n 23 (.s 3 20) (.n 25 (.n 61 (.n 5 (.s 5 20) (.n 7 (.n 62 (.s 1
  61) (.s 2 62) (.n 13 (.s 7 13) (.s 6 13) (.g 13 13 4))) (.s 2 5) (.g 7 43 4)) (.g 4 5 4)) (.s 23
  61) (.g 4 21 4)) (.s 2 23) (.g 21 25 4)) (.g 23 23 4)) (.g 4 24 6)))))) (.g 24 24 4)) (.s 19 64)
  (.g 4 43 4)) (.s 3 19) (.g 3 4 4)) tree11_93_54) (.g 4 24 4))) (.s 2 20) (.n 24 tree11_93_55 (.s
  2 22) (.n 83 (.n 84 (.s 1 83) (.n 82 (.s 1 82) (.s 2 82) (.n 42 (.n 86 (.s 42 44) (.s 2 84) (.n
  5 (.n 6 (.s 1 5) (.n 3 (.n 80 (.s 3 80) (.n 78 (.s 5 78) (.s 2 78) (.n 21 (.s 21 21) (.n 23 (.n
  46 (.s 23 23) (.n 60 (.s 23 60) (.n 25 (.n 30 (.s 5 25) (.s 30 30) (.g 20 30 4)) (.s 21 25) (.g
  25 25 4)) (.g 4 20 4)) (.g 4 46 4)) (.s 2 21) (.g 23 23 4)) (.g 21 21 4))) (.g 20 24 4)) (.s 3
  3) (.g 3 4 4)) (.g 4 24 6)) (.n 3 (.n 7 (.n 6 (.s 1 6) (.n 10 (.s 3 7) (.s 5 5) (.n 8 (.s 1 7)
  (.s 2 6) (.g 4 10 8))) (.g 4 24 6)) (.s 2 5) (.g 7 43 4)) (.s 2 3) (.g 3 4 4)) (.n 21 (.s 21 21)
  (.n 23 (.n 46 (.s 23 23) (.n 60 (.s 23 60) (.n 30 (.n 7 (.s 7 23) (.n 53 (.s 23 30) (.s 7 46)
  (.g 4 4 5)) (.g 7 43 4)) (.s 30 30) (.g 20 30 4)) (.g 4 20 4)) (.g 4 46 4)) (.s 2 21) (.g 23 23
  4)) (.g 20 21 5)))) (.s 42 42) (.g 4 42 4))) (.g 24 24 4)) tree11_93_57 (.g 4 43 4)))

def tree11_93_59 : Tree :=
  .n 82 (.n 83 (.s 1 82) (.n 81 (.s 1 81) (.s 2 81) (.n 41 (.s 41 41) (.n 39 (.s 5 39) (.s 2 39)
  (.n 6 (.s 1 5) (.n 3 (.n 79 (.s 3 79) (.n 8 (.s 3 5) (.s 2 6) (.n 47 (.s 3 44) (.s 6 41) (.n 85
  (.s 3 82) (.s 2 83) (.n 9 (.n 10 (.s 1 9) (.n 91 (.s 9 82) (.n 38 (.s 38 44) (.s 38 41) (.n 12
  (.s 3 9) (.s 2 10) (.n 86 (.n 35 (.s 9 35) (.s 6 35) (.n 93 (.n 14 (.s 5 9) (.n 7 (.s 7 86) (.s
  7 7) (.g 4 7 4)) (.g 14 35 4)) (.s 2 91) (.g 22 35 4))) (.s 2 86) (.g 12 38 4)))) (.g 8 47 4))
  (.g 10 39 4)) (.s 9 79) (.g 4 9 8))))) (.g 4 39 4)) (.s 3 3) (.g 3 4 4)) (.g 6 39 4))) (.g 4 41
  4))) (.g 4 43 4)) (.n 80 (.n 6 (.s 1 5) (.s 6 82) (.n 85 (.s 5 80) (.n 3 (.n 83 (.s 3 80) (.s 2
  83) (.g 4 43 4)) (.s 3 82) (.g 3 4 4)) (.g 6 43 4))) (.s 2 80) (.g 22 22 4)) (.n 6 (.s 1 5) (.n
  3 (.n 8 (.s 3 5) (.s 2 6) (.n 25 (.n 24 (.s 1 24) (.n 48 (.n 26 (.s 1 25) (.s 2 24) (.n 20 (.s 5
  20) (.n 10 (.s 5 5) (.s 10 10) (.n 86 (.n 50 (.s 25 25) (.n 38 (.s 38 48) (.s 38 50) (.g 8 38
  4)) (.g 4 10 4)) (.s 2 86) (.g 4 10 8))) (.g 20 26 4))) (.s 24 24) (.g 4 8 4)) (.g 22 24 4)) (.n
  23 (.n 24 (.s 1 23) (.n 48 (.n 26 (.s 3 23) (.s 2 24) (.n 20 (.s 3 20) (.n 49 (.s 1 48) (.s 24
  25) (.n 10 (.s 5 5) (.s 10 10) (.n 86 (.n 90 (.n 87 (.s 1 86) (.n 89 (.s 1 89) (.s 2 87) (.g 4
  49 4)) (.g 8 43 4)) (.s 2 88) (.g 8 10 8)) (.s 2 86) (.g 4 10 8)))) (.g 20 26 4))) (.s 24 24)
  (.g 4 8 4)) (.g 22 24 4)) (.s 2 23) (.g 23 23 4)) (.n 86 (.n 42 (.s 42 44) (.n 21 (.n 23 (.s 21
  23) (.n 65 (.s 21 44) (.s 23 42) (.g 4 25 4)) (.g 23 23 4)) (.s 21 21) (.g 21 25 4)) (.g 4 42
  4)) (.s 2 86) (.g 25 25 4)))) (.s 3 3) (.g 3 4 4)) (.g 6 22 6))

def tree11_93_60 : Tree :=
  .n 88 (.s 44 44) (.n 5 tree11_93_59 (.n 3 (.n 83 (.n 80 (.s 3 80) (.n 86 (.s 3 83) (.s 2 86) (.n
  7 (.n 82 (.s 1 82) (.s 2 80) (.n 6 (.s 1 6) (.n 8 (.s 1 7) (.s 2 6) (.n 10 (.s 3 7) (.s 5 5) (.g
  4 10 8))) (.g 6 22 6))) (.s 2 5) (.g 7 43 4))) (.g 22 22 4)) (.s 5 83) (.g 4 43 4)) (.s 2 3) (.g
  3 4 4)) (.n 45 (.s 1 44) (.n 9 (.n 53 (.s 9 44) (.n 55 (.n 46 (.s 9 46) (.n 92 (.n 8 (.s 1 8)
  (.s 8 45) (.n 48 (.s 44 48) (.s 2 46) (.g 4 8 4))) (.s 46 46) (.g 4 43 5)) (.g 5 5 4)) (.s 2 53)
  (.g 5 5 5)) (.g 4 4 5)) (.n 54 (.n 53 (.s 1 53) (.n 55 (.s 1 54) (.s 2 53) (.g 5 5 5)) (.g 4 4
  5)) (.s 9 45) (.g 4 5 5)) (.n 90 (.n 46 (.s 44 46) (.n 91 (.s 1 90) (.s 45 46) (.g 5 5 9)) (.g 5
  5 4)) (.s 2 88) (.g 4 5 9))) (.g 4 5 4))) (.n 6 (.n 3 (.s 3 3) (.n 5 (.s 1 5) (.s 2 3) (.n 45
  (.s 1 44) (.n 47 (.n 48 (.s 1 47) (.s 3 45) (.g 4 48 4)) (.s 2 45) (.g 5 47 4)) (.g 4 5 4))) (.g
  3 4 4)) (.n 3 (.n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 7) (.n 45 (.s 1 44) (.n 47 (.s 3 44) (.s
  2 45) (.g 4 7 4)) (.g 7 45 4))) (.g 9 43 4)) (.s 2 6) (.g 8 8 8)) (.s 3 3) (.g 3 4 4)) (.n 82
  (.n 83 (.s 1 82) (.n 85 (.n 3 (.s 3 82) (.n 80 (.n 81 (.s 1 80) (.s 2 81) (.n 5 (.s 5 80) (.s 2
  3) (.g 5 22 6))) (.s 3 80) (.g 22 22 4)) (.g 3 4 4)) (.s 2 83) (.g 6 43 4)) (.g 4 43 4)) (.n 80
  (.n 3 (.n 83 (.s 3 80) (.n 41 (.s 3 41) (.s 41 41) (.n 81 (.s 1 80) (.s 2 81) (.g 4 41 4))) (.g
  4 43 4)) (.n 85 (.n 5 (.s 5 80) (.s 2 3) (.n 84 (.s 1 84) (.s 2 82) (.g 5 43 4))) (.s 3 82) (.g
  6 43 4)) (.g 3 4 4)) (.s 2 80) (.g 22 22 4)) (.g 6 22 6)))

def tree11_93_61 : Tree :=
  .n 11 (.n 3 (.n 14 (.s 3 11) (.n 41 (.s 3 41) (.n 55 (.s 11 44) (.s 14 41) (.n 6 (.s 3 3) (.n 8
  (.s 3 8) (.s 2 6) (.n 88 (.s 44 44) (.n 74 (.n 77 (.s 3 74) (.n 47 (.s 3 44) (.s 6 41) (.n 91
  (.n 17 (.s 17 74) (.n 23 (.n 34 (.s 11 23) (.s 17 17) (.g 4 34 1)) (.s 6 17) (.g 23 23 1)) (.g 4
  4 1)) (.s 14 77) (.g 8 47 4))) (.g 1 4 8)) (.s 14 74) (.g 1 1 8)) (.g 8 8 8))) (.n 16 (.n 5 (.s
  5 11) (.n 19 (.s 3 16) (.s 5 14) (.g 4 6 1)) (.g 4 6 5)) (.s 2 14) (.g 1 6 1)))) (.g 1 4 4)) (.g
  1 4 1)) (.n 5 (.n 6 (.s 5 6) (.s 3 3) (.n 16 (.s 5 11) (.n 14 (.n 19 (.s 5 14) (.s 3 16) (.g 4 6
  1)) (.s 2 14) (.g 1 4 1)) (.g 1 6 1))) (.s 2 3) (.n 55 (.s 11 44) (.n 53 (.n 42 (.s 11 42) (.n
  45 (.n 6 (.n 17 (.s 6 11) (.n 38 (.s 6 38) (.s 17 38) (.g 1 1 4)) (.g 4 4 1)) (.s 3 3) (.n 21
  (.n 64 (.s 11 53) (.n 66 (.s 21 45) (.s 2 64) (.g 6 6 6)) (.g 4 6 6)) (.s 21 21) (.g 6 6 1)))
  (.s 3 42) (.g 4 5 4)) (.g 1 5 4)) (.s 2 53) (.g 4 4 5)) (.g 5 5 5))) (.n 33 (.s 11 33) (.n 31
  (.n 13 (.s 13 31) (.n 42 (.s 11 31) (.n 15 (.n 29 (.s 15 29) (.s 13 29) (.g 1 1 3)) (.s 2 13)
  (.g 3 3 1)) (.g 3 3 4)) (.g 1 3 1)) (.s 2 31) (.g 1 3 3)) (.g 3 3 3))) (.n 22 (.s 22 22) (.s 11
  11) (.n 9 (.n 35 (.s 9 35) (.n 53 (.s 9 44) (.n 18 (.s 9 9) (.s 18 35) (.n 88 (.s 44 44) (.s 35
  53) (.n 51 (.n 7 (.s 7 44) (.n 5 (.n 14 (.s 5 9) (.s 7 7) (.g 1 4 1)) (.s 2 5) (.g 4 5 1)) (.g 7
  18 7)) (.s 2 51) (.g 1 51 4)))) (.g 22 22 1)) (.g 4 22 1)) (.s 2 9) (.g 4 9 1))) (.g 1 1 1)

def tree11_93_62 : Tree :=
  .n 86 (.n 90 (.n 48 (.s 42 48) (.n 37 (.s 5 37) (.n 39 (.s 3 39) (.s 2 37) (.n 83 (.s 3 83) (.n
  47 (.s 5 42) (.s 37 47) (.n 7 (.n 91 (.s 1 90) (.n 79 (.s 7 79) (.n 81 (.s 5 81) (.s 2 79) (.n
  85 (.s 1 85) (.s 2 83) (.n 10 (.s 3 7) (.n 93 (.s 3 90) (.s 2 91) (.n 11 (.n 18 (.s 7 11) (.n 9
  (.n 12 (.s 1 11) (.s 2 10) (.n 33 (.s 9 33) (.n 35 (.s 7 35) (.s 2 33) (.n 22 (.s 11 11) (.s 22
  22) (.g 22 35 4))) (.g 12 33 4))) (.s 9 9) (.g 4 9 8)) (.g 18 39 4)) (.s 11 37) (.g 11 46 4)))
  (.g 10 39 4)))) (.g 4 39 4)) (.g 8 47 4)) (.s 7 37) (.g 4 7 4))) (.g 8 39 4))) (.n 81 (.s 5 81)
  (.n 83 (.s 3 83) (.s 2 81) (.n 10 (.s 5 5) (.n 39 (.s 3 39) (.n 87 (.s 1 86) (.s 6 81) (.n 91
  (.s 1 90) (.s 10 81) (.n 9 (.n 14 (.s 5 9) (.n 7 (.n 12 (.s 3 9) (.s 2 10) (.n 35 (.s 7 35) (.n
  33 (.s 9 33) (.s 2 33) (.n 22 (.n 11 (.s 11 11) (.n 15 (.s 7 15) (.n 73 (.n 80 (.s 7 73) (.n 21
  (.s 1 21) (.s 6 15) (.n 78 (.s 5 73) (.s 2 78) (.g 21 21 4))) (.g 4 4 8)) (.s 11 73) (.g 4 33
  4)) (.g 4 15 8)) (.g 4 11 8)) (.s 22 22) (.g 22 33 4))) (.g 12 35 4))) (.s 7 7) (.g 4 7 8)) (.g
  14 37 4)) (.s 9 39) (.g 9 46 4)))) (.g 8 39 4)) (.g 10 37 4))) (.g 8 37 4))) (.g 4 8 4)) (.s 6
  84) (.g 8 46 4)) (.s 2 84) (.g 4 46 4)

def tree11_93_63 : Tree :=
  .n 39 (.n 47 (.s 39 47) (.n 49 (.s 39 49) (.s 2 47) (.n 89 (.s 1 88) (.n 93 (.s 5 88) (.n 91 (.s
  3 88) (.s 2 89) (.n 6 (.s 1 5) (.n 38 (.s 1 38) (.s 6 38) (.n 78 (.s 39 39) (.n 11 (.n 15 (.n 84
  (.n 83 (.s 1 83) (.s 6 83) (.n 12 (.s 1 11) (.s 6 6) (.n 35 (.n 51 (.s 35 51) (.n 7 (.n 22 (.s 7
  15) (.s 22 22) (.n 50 (.s 11 39) (.s 6 44) (.n 10 (.s 1 10) (.n 33 (.n 48 (.s 15 33) (.n 66 (.s
  33 33) (.n 56 (.n 41 (.s 15 41) (.s 2 41) (.n 14 (.s 1 14) (.n 29 (.n 62 (.s 29 33) (.s 14 48)
  (.g 4 22 4)) (.s 14 29) (.g 22 29 4)) (.g 14 41 4))) (.s 10 56) (.g 8 12 4)) (.g 8 22 4)) (.g 4
  8 4)) (.s 10 33) (.g 22 33 4)) (.g 4 10 4)))) (.s 7 44) (.g 8 12 7)) (.g 4 51 4)) (.s 35 43) (.g
  12 35 4)))) (.s 6 78) (.g 4 8 8)) (.s 15 78) (.g 4 15 8)) (.s 11 78) (.g 4 11 8)) (.g 4 38 4)))
  (.g 6 49 4))) (.g 8 49 4)) (.g 4 49 4))) (.g 4 47 4)) (.n 82 (.n 83 (.s 1 82) (.s 39 44) (.n 41
  (.s 41 41) (.s 2 39) (.n 6 (.s 1 5) (.n 10 (.s 5 5) (.n 81 (.s 1 81) (.n 85 (.s 1 85) (.n 79 (.s
  3 79) (.s 2 79) (.n 91 (.s 3 88) (.s 6 85) (.n 11 (.n 14 (.s 3 11) (.n 12 (.s 1 11) (.s 2 10)
  (.n 16 (.s 5 11) (.s 2 14) (.n 22 (.s 11 11) (.s 22 22) (.n 25 (.n 29 (.n 33 (.n 62 (.s 29 33)
  (.n 66 (.s 33 33) (.n 27 (.n 52 (.s 25 27) (.s 10 52) (.g 4 12 4)) (.s 27 39) (.g 16 27 4)) (.g
  8 22 4)) (.g 4 22 4)) (.s 6 33) (.g 22 33 4)) (.s 10 29) (.g 22 29 4)) (.s 14 25) (.g 22 25
  4))))) (.g 14 41 4)) (.n 9 (.n 13 (.n 14 (.s 1 13) (.n 12 (.s 1 12) (.s 2 10) (.n 16 (.s 3 13)
  (.s 2 14) (.n 22 (.s 9 13) (.s 11 11) (.n 21 (.n 29 (.n 33 (.n 70 (.n 62 (.s 29 33) (.n 35 (.s
  35 35) (.n 27 (.n 48 (.s 21 27) (.s 14 48) (.g 4 8 4)) (.s 27 35) (.g 16 27 4)) (.g 8 35 4)) (.g
  4 22 4)) (.s 11 70) (.g 12 22 4)) (.s 6 33) (.g 22 33 4)) (.s 10 29) (.g 22 29 4)) (.s 10 11)
  (.g 21 22 4))))) (.g 14 41 4)) (.s 2 11) (.g 13 42 4)) (.s 2 9) (.g 9 42 4)) (.g 4 11 8)))) (.g
  8 41 4)) (.g 4 41 4)) (.g 10 41 4)) (.g 6 41 4)))) (.s 39 43) (.g 4 42 4)) (.n 83 (.s 3 83) (.n
  81 (.s 5 81) (.s 2 81) (.n 6 (.s 1 5) (.n 12 (.n 7 (.s 5 7) (.n 9 (.s 3 9) (.s 2 7) (.g 9 42 4))
  (.g 7 8 8)) (.s 6 6) (.g 12 39 4)) (.g 6 39 4))) (.g 8 39 4))

def tree11_93_64 : Tree :=
  .n 43 (.n 48 (.s 5 43) (.n 86 (.s 43 43) (.n 84 (.n 46 (.s 3 43) (.s 2 44) (.n 6 (.s 1 5) (.n 80
  (.n 38 (.s 5 38) (.s 6 38) (.n 37 (.s 37 43) (.n 81 (.s 1 80) (.s 37 44) (.n 41 (.s 41 43) (.n
  85 (.s 1 84) (.s 37 48) (.n 45 (.s 43 45) (.s 41 45) (.g 4 45 4))) (.g 4 41 4))) (.n 77 (.s 3
  77) (.n 81 (.s 1 80) (.n 75 (.s 5 75) (.s 2 75) (.n 83 (.s 1 83) (.s 2 81) (.n 9 (.n 10 (.s 1 9)
  (.n 52 (.s 9 43) (.n 87 (.s 1 87) (.s 6 81) (.n 14 (.s 5 9) (.n 7 (.n 12 (.s 3 9) (.s 2 10) (.n
  92 (.n 85 (.s 1 84) (.n 34 (.s 9 34) (.s 10 34) (.n 91 (.s 1 91) (.s 6 85) (.n 18 (.s 9 9) (.n
  16 (.s 7 9) (.s 2 14) (.n 68 (.n 25 (.s 25 43) (.s 25 52) (.n 22 (.n 65 (.s 3 65) (.n 13 (.s 9
  13) (.s 13 52) (.g 13 34 4)) (.g 4 25 4)) (.s 22 22) (.g 22 25 4))) (.s 18 68) (.g 16 16 4)))
  (.g 18 37 4)))) (.g 12 37 4)) (.s 6 86) (.g 8 12 8))) (.s 7 7) (.g 4 8 7)) (.g 14 37 4))) (.g 8
  8 4)) (.g 10 37 4)) (.s 9 77) (.g 9 38 4)))) (.g 8 37 4)) (.g 4 37 4)))) (.s 6 80) (.g 4 4 8))
  (.g 4 6 4))) (.s 2 84) (.g 4 8 8)) (.g 8 42 4)) (.g 4 8 4)) (.n 86 (.n 87 (.s 1 86) (.s 43 44)
  tree11_93_63) (.s 43 43) (.g 8 42 4)) (.n 83 (.s 5 83) (.n 87 (.s 1 87) (.n 85 (.s 3 85) (.s 2
  83) (.n 6 (.s 1 5) (.n 89 (.s 1 88) (.s 2 87) (.n 10 (.s 5 5) (.n 93 (.s 5 88) (.s 6 87) (.n 35
  (.n 53 (.s 35 53) (.n 9 (.n 14 (.s 5 9) (.n 30 (.s 5 30) (.s 14 30) (.n 70 (.s 35 35) (.n 13 (.n
  17 (.n 12 (.s 1 12) (.s 2 10) (.n 56 (.n 16 (.s 1 16) (.s 2 14) (.n 68 (.n 33 (.s 33 35) (.n 19
  (.n 37 (.s 19 37) (.s 33 37) (.g 12 37 4)) (.s 14 19) (.g 19 30 4)) (.g 16 33 4)) (.s 2 68) (.g
  16 16 4))) (.s 14 56) (.g 8 12 4))) (.s 17 53) (.g 4 17 8)) (.s 13 70) (.g 4 13 8)) (.g 4 30
  4))) (.g 14 43 4)) (.s 9 44) (.g 4 9 8)) (.g 4 53 4)) (.n 45 (.n 48 (.s 3 45) (.s 35 48) (.g 4 8
  4)) (.s 10 35) (.g 4 45 4)) (.n 22 (.n 11 (.s 11 11) (.n 17 (.s 5 17) (.s 6 11) (.g 4 17 8)) (.g
  11 42 4)) (.s 22 22) (.g 22 35 4)))) (.g 10 43 4))) (.g 6 43 4))) (.g 8 43 4)) (.g 4 43 4))

def tree11_93_65 : Tree :=
  .n 3 (.n 88 (.n 42 (.n 46 (.s 42 46) (.s 2 44) (.n 6 (.s 1 5) (.n 8 (.s 3 5) (.s 2 6) (.n 84 (.s
  42 42) tree11_93_62 (.g 4 8 8))) (.g 4 6 4))) (.s 2 42) (.n 8 (.s 3 5) (.n 6 (.s 1 5) (.s 2 6)
  (.n 46 (.n 10 (.s 5 5) (.s 2 8) (.n 52 (.n 36 (.s 36 52) (.s 8 36) (.n 41 (.s 5 41) (.n 82 (.n
  43 (.s 3 43) (.s 2 41) (.n 85 (.s 3 82) (.s 41 44) (.g 6 43 4))) (.s 41 41) (.g 4 42 4)) (.n 83
  (.s 5 83) (.n 81 (.n 76 (.s 5 76) (.n 78 (.s 3 78) (.s 2 76) (.g 6 36 4)) (.g 4 36 4)) (.s 2 81)
  (.g 4 41 4)) (.g 6 41 4)))) (.s 8 44) (.g 6 10 4))) (.s 2 44) (.g 4 6 4))) tree11_93_64)) (.s 44
  44) (.n 8 (.s 3 5) (.n 6 (.s 1 5) (.s 2 6) (.n 10 (.s 5 5) (.s 2 8) (.n 52 (.n 26 (.s 26 26) (.n
  24 (.n 28 (.s 24 28) (.s 2 26) (.g 6 28 6)) (.s 2 24) (.g 10 24 6)) (.g 26 26 4)) (.s 8 44) (.g
  6 10 4)))) (.g 8 8 8))) (.n 6 (.s 1 5) (.s 3 3) (.n 46 (.n 63 (.n 62 (.s 1 62) (.n 64 (.s 1 63)
  (.s 2 62) (.g 4 6 6)) (.g 4 4 6)) (.n 66 (.n 61 (.s 5 61) (.s 2 61) (.n 65 (.s 1 65) (.s 2 63)
  (.n 23 (.s 23 23) (.n 21 (.n 25 (.s 21 25) (.s 2 23) (.g 4 25 4)) (.s 2 21) (.g 4 21 4)) (.g 6
  23 4)))) (.s 3 63) (.g 6 6 6)) (.n 23 (.s 23 23) (.n 21 (.n 25 (.s 21 25) (.s 2 23) (.n 67 (.s
  21 46) (.s 23 44) (.g 6 25 4))) (.s 2 21) (.g 6 21 4)) (.g 4 23 4))) (.s 2 44) (.g 4 6 4))) (.n
  42 (.n 43 (.s 1 42) (.n 41 (.s 1 41) (.s 2 41) (.n 10 (.s 5 5) (.n 33 (.n 34 (.s 1 33) (.s 10
  34) (.g 3 4 3)) (.s 10 33) (.g 3 3 3)) (.g 4 10 3))) (.g 3 4 4)) (.s 2 42) (.g 3 3 4))

def tree11_93_66 : Tree :=
  .n 8 (.n 9 (.s 1 8) (.n 7 (.s 1 7) (.s 2 5) (.n 6 (.s 3 3) (.n 50 (.n 11 (.s 3 8) (.s 2 9) (.n
  51 (.s 1 50) (.n 58 (.s 8 50) (.n 53 (.s 3 50) (.s 2 51) (.n 10 (.n 13 (.s 3 10) (.n 71 (.n 74
  (.s 3 71) (.n 18 (.s 8 10) (.s 5 13) (.n 61 (.s 10 61) (.s 13 61) (.g 7 18 4))) (.g 4 7 7)) (.s
  13 58) (.g 4 4 7)) (.g 4 13 4)) (.s 5 5) (.g 7 10 4))) (.g 11 11 4)) (.g 4 11 4))) (.s 6 44) (.g
  7 7 4)) (.g 6 7 4))) (.g 4 9 4)) (.n 6 (.s 3 3) (.s 2 6) (.n 7 (.n 46 (.n 10 (.s 3 7) (.s 2 8)
  (.n 52 (.n 39 (.s 7 39) (.s 5 39) (.n 24 (.n 48 (.s 24 24) (.n 50 (.n 74 (.s 24 50) (.n 79 (.n
  22 (.s 22 24) (.s 22 22) (.n 82 (.s 3 79) (.s 8 74) (.g 6 22 6))) (.s 5 74) (.g 4 39 4)) (.g 10
  10 6)) (.s 2 48) (.g 4 10 4)) (.g 6 6 4)) (.n 26 (.s 26 26) (.s 2 24) (.n 88 (.n 81 (.s 7 81)
  (.n 89 (.s 1 88) (.s 8 81) (.g 4 49 4)) (.g 6 39 4)) (.s 44 44) (.g 26 26 4))) (.n 88 (.n 81 (.s
  7 81) (.n 89 (.s 1 88) (.s 8 81) (.g 4 49 4)) (.g 6 39 4)) (.s 44 44) (.g 10 24 6)))) (.s 8 44)
  (.g 6 10 4))) (.s 2 44) (.g 4 6 4)) (.s 2 5) (.g 6 7 4))) (.n 88 (.n 89 (.s 1 88) (.n 87 (.s 1
  87) (.s 2 87) (.n 7 (.n 91 (.s 3 88) (.s 2 89) (.n 6 (.s 1 6) (.n 11 (.n 10 (.s 1 10) (.s 5 5)
  (.n 45 (.n 50 (.n 43 (.s 7 43) (.n 48 (.s 3 45) (.s 5 43) (.g 4 8 4)) (.g 8 43 4)) (.s 6 44) (.g
  4 10 4)) (.s 44 45) (.g 10 45 4))) (.s 5 6) (.g 4 11 8)) (.g 6 49 4))) (.s 2 5) (.g 7 8 8))) (.g
  4 49 4)) (.s 44 44) (.g 8 8 8))

def tree11_93_67 : Tree :=
  .n 33 (.n 42 (.s 9 33) (.s 2 42) (.n 6 (.n 3 (.s 3 3) (.n 5 (.n 11 (.s 5 6) (.n 14 (.s 5 9) (.s
  3 11) (.g 1 4 1)) (.g 1 1 1)) (.s 2 3) (.g 1 5 4)) (.g 3 3 4)) (.n 3 (.n 38 (.n 5 (.s 5 33) (.n
  41 (.s 3 38) (.n 11 (.n 82 (.n 14 (.s 3 11) (.n 79 (.s 3 79) (.n 93 (.s 11 82) (.s 14 79) (.g 42
  42 1)) (.g 1 42 4)) (.g 1 4 1)) (.s 41 41) (.g 4 42 4)) (.s 5 6) (.g 1 1 1)) (.g 1 4 4)) (.g 1 5
  4)) (.s 6 38) (.g 1 1 4)) (.s 3 3) (.g 3 3 4)) (.n 46 (.n 55 (.s 9 46) (.n 11 (.n 57 (.s 11 46)
  (.s 2 55) (.g 6 42 1)) (.s 11 44) (.g 1 1 1)) (.g 4 42 1)) (.s 2 44) (.g 4 6 4)))) (.n 11 (.n 22
  (.s 11 11) (.s 22 22) (.n 35 (.n 46 (.s 11 35) (.s 2 44) (.n 77 (.n 86 (.s 9 77) (.n 53 (.n 62
  (.s 9 53) (.n 42 (.s 11 42) (.s 2 42) (.n 29 (.n 6 (.s 6 29) (.n 38 (.s 9 29) (.s 6 38) (.g 1 1
  4)) (.g 4 6 4)) (.s 29 33) (.g 4 29 1))) (.g 4 22 4)) (.s 33 53) (.g 22 22 1)) (.g 4 46 4)) (.s
  33 44) (.g 22 46 1))) (.s 2 33) (.g 4 22 1))) (.s 11 33) (.g 1 1 1)) (.n 46 (.n 23 (.s 23 23)
  (.n 3 (.n 12 (.s 3 9) (.n 11 (.n 14 (.s 3 11) (.s 2 12) (.g 1 4 1)) (.s 11 12) (.g 1 1 1)) (.g
  12 12 1)) (.n 20 (.n 11 (.s 9 11) (.n 12 (.n 14 (.n 26 (.s 12 14) (.s 3 23) (.n 88 (.n 66 (.s 20
  46) (.n 68 (.s 20 68) (.s 2 66) (.g 26 33 1)) (.g 4 26 4)) (.s 44 44) (.g 26 26 4))) (.s 3 11)
  (.g 1 4 1)) (.s 11 12) (.g 12 12 1)) (.g 1 1 1)) (.s 3 20) (.g 4 20 1)) (.g 3 3 3)) (.g 1 23 1))
  (.s 2 44) (.g 4 33 1))

def tree11_93_68 : Tree :=
  .n 1 (.n 5 tree11_93_65 (.n 3 (.n 49 (.n 46 (.s 3 46) (.s 2 44) (.n 6 (.s 3 3) (.n 50 (.s 1 49)
  (.s 6 44) (.n 7 (.n 10 (.s 3 7) (.s 5 5) (.g 4 10 4)) (.s 2 5) (.g 7 7 4))) (.g 4 6 4))) (.s 5
  44) tree11_93_66) (.s 2 3) (.n 42 (.n 43 (.s 1 42) (.n 41 (.s 1 41) (.s 2 41) (.n 7 (.n 10 (.n
  11 (.s 1 10) (.n 49 (.s 7 42) (.s 5 44) (.n 9 (.s 1 9) (.s 2 9) (.g 4 9 4))) (.g 3 11 3)) (.s 5
  5) (.g 4 10 3)) (.s 2 5) (.g 7 7 3))) (.g 3 4 4)) (.s 2 42) (.g 3 3 4))) (.n 46 (.n 45 (.s 1 45)
  (.n 47 (.s 1 46) (.s 2 45) (.n 88 (.n 87 (.s 1 87) (.n 42 (.s 42 46) (.s 2 42) (.n 89 (.s 1 88)
  (.s 2 87) (.n 22 (.n 11 (.s 11 11) (.n 9 (.n 55 (.s 9 46) (.s 11 44) (.g 5 5 5)) (.s 2 9) (.g 4
  4 9)) (.g 11 42 4)) (.s 22 22) (.g 22 22 5)))) (.g 4 47 4)) (.s 44 44) (.g 5 47 4))) (.g 4 5 4))
  (.s 2 44) (.g 5 5 4))) (.s 1 1) (.n 9 tree11_93_67 (.n 11 (.n 22 (.s 11 11) (.s 22 22) (.n 35
  (.n 53 (.n 18 (.s 18 35) (.s 9 9) (.n 88 (.s 35 53) (.s 44 44) (.n 7 (.n 14 (.s 7 7) (.n 28 (.s
  7 28) (.s 14 14) (.g 1 18 1)) (.g 1 4 1)) (.s 2 7) (.g 7 18 7)))) (.s 9 44) (.g 22 22 1)) (.s 9
  35) (.g 4 22 1))) (.s 2 9) (.g 1 1 1)) (.n 22 (.n 46 (.n 11 (.s 11 11) (.n 3 (.n 19 (.s 3 19)
  (.n 49 (.s 3 46) (.n 17 (.n 38 (.n 14 (.s 3 14) (.n 25 (.s 3 22) (.s 11 14) (.n 8 (.s 8 38) (.s
  8 11) (.g 8 8 1))) (.g 1 4 1)) (.s 11 38) (.g 1 1 4)) (.s 2 17) (.g 4 4 1)) (.g 4 9 4)) (.g 1 9
  1)) (.n 14 (.n 41 (.n 19 (.s 19 22) (.n 27 (.s 14 27) (.n 17 (.n 38 (.n 8 (.s 8 14) (.s 3 8) (.n
  21 (.s 17 21) (.s 2 19) (.g 4 8 1))) (.s 11 27) (.g 1 1 4)) (.s 2 17) (.g 4 4 1)) (.g 9 9 1))
  (.g 1 9 1)) (.s 3 41) (.g 1 4 4)) (.s 3 11) (.g 1 4 1)) (.n 13 (.n 33 (.s 13 33) (.s 11 33) (.g
  3 3 3)) (.s 2 11) (.g 1 3 1))) (.g 1 1 1)) (.s 2 44) (.g 1 9 4)) (.s 22 22) (.g 4 9 1)))

def tree11_93_69 : Tree :=
  .n 4 (.n 8 (.s 4 4) (.n 10 (.n 6 (.s 4 6) (.s 2 6) (.n 74 tree11_93_35 (.n 66 (.n 76 (.s 10 66)
  (.s 2 74) (.n 16 (.n 82 (.s 16 66) (.s 8 74) (.n 14 (.s 4 10) (.n 7 (.n 11 (.s 4 7) (.n 12 (.s 4
  12) (.s 2 12) (.n 72 (.n 88 (.s 16 72) (.s 14 74) (.n 28 (.n 17 (.s 7 10) (.n 3 (.s 3 4) (.s 3
  8) (.n 1 (.n 15 (.s 1 15) (.s 2 15) (.n 57 (.n 58 (.s 1 57) (.n 75 (.n 85 (.s 10 75) (.s 11 74)
  (.n 29 (.s 1 28) (.s 29 29) (.g 29 29 3))) (.s 17 58) (.g 6 15 6)) (.g 3 58 3)) (.s 17 57) (.g
  15 15 3))) (.s 1 1) (.g 3 76 1))) (.g 17 17 6)) (.s 14 14) (.g 6 28 6))) (.s 2 72) (.g 6 12 6)))
  (.g 11 11 6)) (.s 7 7) (.g 6 7 7)) (.g 14 14 6))) (.s 8 8) (.g 6 16 6))) (.s 8 66) (.g 6 6 6))
  (.n 14 (.s 4 10) tree11_93_36 (.g 6 14 6)))) (.s 2 8) (.n 6 (.n 5 (.n 1 (.s 1 4) (.s 1 1) (.n 11
  (.s 5 6) (.n 3 (.s 3 3) (.s 3 8) (.n 13 (.n 9 (.s 4 5) (.s 2 9) (.n 19 (.s 6 13) (.s 8 11) (.g 1
  9 1))) (.s 2 11) (.g 1 3 1))) (.g 1 1 1))) (.n 3 (.s 3 3) (.s 2 3) tree11_93_37) tree11_93_45)
  (.s 2 6) (.n 70 (.n 66 (.s 4 66) (.n 74 (.s 4 70) (.s 8 66) (.g 10 10 6)) (.g 6 6 6))
  tree11_93_46 (.g 6 10 6)))) (.n 1 tree11_93_49 (.s 1 1) (.n 18 tree11_93_50 tree11_93_51 (.g 1 8
  1)))) (.s 2 2) (.n 44 (.n 1 (.n 43 (.s 1 43) (.n 45 (.s 1 44) (.s 2 43) (.n 41 (.n 85 (.s 41 44)
  (.n 42 (.s 1 41) (.s 42 43) (.n 3 (.s 3 41) (.n 82 (.s 41 41) (.s 3 82) (.g 4 42 4)) (.g 3 3
  4))) (.g 4 45 4)) (.s 2 41) (.n 86 (.n 85 (.s 1 85) (.n 42 (.s 42 44) (.s 42 43) (.n 87 (.s 1
  86) (.s 2 85) tree11_93_52)) (.g 4 45 4)) (.s 43 43) tree11_93_53))) (.n 22 (.s 22 22)
  tree11_93_58 tree11_93_60)) (.s 1 1) tree11_93_61) tree11_93_68 (.g 4 4 4))

def tree11_93_70 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 16 (.s 6 10) (.s 5 11) (.n 39 (.s 6 33) (.s 5 39) (.n 1 (.n 21 (.s 1
  21) (.n 23 (.s 1 22) (.s 21 23) (.n 3 (.s 3 3) (.n 43 (.s 10 33) (.n 14 (.n 36 (.s 14 22) (.n 57
  (.n 35 (.s 22 35) (.n 32 (.s 1 32) (.s 3 32) (.n 7 (.s 1 6) (.s 7 36) (.g 7 7 2))) (.g 2 35 2))
  (.s 21 36) (.g 16 23 2)) (.g 2 16 2)) (.s 3 11) (.g 14 23 2)) (.g 2 23 2)) (.g 2 3 2))) (.g 16
  21 2)) (.n 4 (.s 4 6) (.s 1 4) (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.s 1 11) (.n 32 (.s 10 22) (.n 21
  (.n 35 (.n 15 (.s 6 15) (.n 25 (.s 10 25) (.n 17 (.n 7 (.s 7 10) (.s 7 25) (.g 7 12 4)) (.s 15
  17) (.g 4 17 2)) (.g 12 25 2)) (.g 4 15 4)) (.s 3 32) (.g 2 35 2)) (.s 11 21) (.g 16 21 2)) (.g
  2 12 2))) (.g 3 16 4))) (.n 12 (.s 6 6) (.n 23 (.s 10 23) (.s 11 12) (.g 23 23 1)) (.g 1 2
  1))))) (.g 5 5 5)) (.n 5 (.n 1 (.s 1 5) (.s 1 10) (.n 20 (.n 21 (.n 12 (.s 6 6) (.n 13 (.s 13
  20) (.n 54 (.s 21 33) (.s 10 44) (.n 3 (.s 3 3) (.s 3 10) (.n 25 (.s 5 20) (.s 12 13) (.g 2 25
  3)))) (.g 2 2 1)) (.g 1 2 1)) (.s 10 11) (.g 1 2 2)) (.s 10 10) (.g 1 1 2))) (.s 5 5) (.g 5 5
  5)) (.n 27 (.s 6 27) (.n 38 (.n 5 (.s 5 33) (.n 16 (.s 6 16) (.s 5 11) (.n 71 (.s 33 38) (.s 27
  44) (.n 32 (.s 6 32) (.s 5 27) (.n 3 (.s 3 3) (.n 12 (.s 6 6) (.n 30 (.n 7 (.n 36 (.s 6 30) (.n
  39 (.s 6 33) (.s 3 36) (.n 14 (.s 7 7) (.s 3 11) (.g 14 39 2))) (.g 2 16 2)) (.s 5 7) (.g 7 7
  2)) (.s 3 27) (.g 2 10 2)) (.g 2 12 2)) (.g 2 3 3))))) (.g 5 5 5)) (.s 11 27) (.g 10 10 2)) (.g
  10 27 2))

def tree11_93_71 : Tree :=
  .n 4 (.n 26 (.s 4 22) (.n 37 (.s 4 33) (.s 11 26) (.n 13 (.n 92 (.n 35 (.s 13 22) (.n 79 (.s 13
  79) (.s 35 44) (.g 6 55 2)) (.g 2 35 2)) (.s 26 66) (.g 37 37 2)) (.s 13 13) (.g 6 13 2))) (.g 2
  6 2)) (.n 62 (.n 31 (.s 31 31) (.n 35 (.n 40 (.s 22 40) (.s 4 40) (.n 20 (.n 27 (.s 27 35) (.s 4
  27) (.n 7 (.n 10 (.s 10 10) (.n 26 (.s 7 26) (.n 5 (.n 30 (.s 5 30) (.s 4 26) (.g 6 6 2)) (.s 5
  5) (.g 5 5 5)) (.g 2 6 2)) (.g 10 27 2)) (.s 4 7) (.g 2 7 2))) (.s 11 20) (.g 2 20 2))) (.s 4
  31) (.g 2 35 2)) (.g 6 31 2)) (.s 4 62) (.g 2 6 6)) (.n 13 (.n 35 (.s 13 22) (.n 46 (.s 13 33)
  (.s 11 35) (.g 4 6 4)) (.g 2 35 2)) (.n 24 (.n 26 (.n 31 (.n 46 (.s 22 24) (.n 48 (.s 22 26) (.n
  5 (.s 5 26) (.n 62 (.s 31 31) (.n 64 (.s 31 33) (.n 35 (.n 75 (.n 42 (.s 33 42) (.n 40 (.s 35
  40) (.n 53 (.s 22 31) (.s 5 48) (.n 29 (.n 58 (.s 29 29) (.n 60 (.s 29 31) (.n 30 (.n 15 (.s 15
  15) (.n 28 (.n 57 (.s 22 35) (.s 5 57) (.n 37 (.n 1 (.s 1 28) (.n 59 (.s 22 37) (.s 1 58) (.n 21
  (.n 39 (.n 3 (.s 3 21) (.n 51 (.s 21 30) (.s 3 48) (.n 71 (.n 61 (.s 22 39) (.s 1 60) (.n 41 (.s
  30 41) (.s 1 40) (.g 2 41 2))) (.s 5 66) (.g 2 51 2))) (.g 2 3 6)) (.s 1 39) (.g 2 39 2)) (.s 21
  21) (.g 2 21 4))) (.g 1 2 6)) (.s 5 37) (.g 2 37 2))) (.s 13 15) (.g 4 6 2)) (.g 2 15 4)) (.s 30
  30) (.g 6 6 2)) (.g 2 4 6)) (.g 2 2 6)) (.s 11 29) (.g 6 29 2))) (.g 2 2 4)) (.g 2 4 4)) (.s 11
  64) (.g 2 55 2)) (.s 11 35) (.g 2 35 2)) (.g 4 6 6)) (.g 2 6 6)) (.g 4 6 5)) (.g 6 6 4)) (.g 4 6
  4)) (.s 13 31) (.g 6 31 2)) (.s 13 13) (.g 2 6 2)) (.s 11 13) (.g 2 4 2)) (.g 6 13 4))

def tree11_93_72 : Tree :=
  .n 88 (.n 6 (.s 3 3) (.n 17 (.s 5 17) (.s 6 11) (.n 8 (.s 3 5) (.n 52 (.n 36 (.s 36 52) (.s 8
  36) (.n 55 (.s 3 52) (.s 11 44) (.n 4 (.n 1 (.s 1 3) (.n 9 (.s 4 5) (.s 1 8) (.g 9 9 2)) (.g 1
  17 2)) (.s 4 4) (.g 4 33 2)))) (.s 8 44) (.g 17 17 2)) (.n 91 (.s 3 88) (.n 85 (.s 3 85) (.s 6
  85) (.n 50 (.n 53 (.s 3 50) (.n 9 (.n 59 (.s 9 50) (.s 6 53) (.g 8 33 2)) (.s 9 44) (.g 2 2 9))
  (.g 2 33 2)) (.s 6 44) (.g 17 50 2))) (.g 2 17 8)))) (.n 66 (.s 22 66) (.n 93 (.s 5 88) (.n 27
  (.s 5 22) (.s 27 66) (.n 83 (.s 5 83) (.n 72 (.n 17 (.s 5 17) (.s 17 66) (.n 77 (.s 5 72) (.s 11
  66) (.g 6 17 6))) (.s 11 72) (.g 27 27 2)) (.g 2 27 6))) (.g 6 33 6)) (.g 6 6 6))) (.s 44 44)
  (.n 8 (.s 3 5) (.n 19 (.s 3 19) (.s 8 11) (.n 4 (.n 1 (.s 1 3) (.n 7 (.s 3 4) (.s 1 7) (.n 18
  (.s 4 18) (.n 27 (.s 5 22) (.n 35 (.n 70 (.s 35 35) (.n 9 (.s 4 5) (.s 1 8) (.n 16 (.n 29 (.n 81
  (.n 51 (.s 16 35) (.n 34 (.s 5 29) (.n 85 (.s 4 81) (.s 34 51) (.g 2 2 9)) (.g 7 9 2)) (.g 19 51
  2)) (.s 11 70) (.g 9 9 7)) (.s 11 18) (.g 2 9 2)) (.s 8 8) (.g 9 16 7))) (.g 19 33 2)) (.s 8 27)
  (.g 35 35 2)) (.g 2 7 2)) (.g 7 18 7))) (.n 52 (.n 9 (.s 4 5) (.n 47 (.s 5 47) (.n 56 (.s 4 52)
  (.s 9 47) (.g 19 19 2)) (.g 19 19 1)) (.g 1 9 1)) (.s 8 44) (.g 1 33 2))) (.s 4 4) (.g 19 33
  4))) (.g 8 8 8))

def tree11_93_73 : Tree :=
  .n 21 (.n 1 (.s 1 21) (.n 42 (.s 21 21) (.n 53 (.n 84 (.n 32 (.s 21 32) (.n 43 (.s 21 22) (.s 1
  42) (.n 75 (.s 22 53) (.n 31 (.s 22 31) (.s 1 31) (.n 74 (.s 21 53) (.s 1 74) (.n 6 (.n 28 (.s 6
  22) (.n 25 (.n 46 (.s 21 25) (.n 23 (.n 61 (.s 23 61) (.n 62 (.s 22 62) (.s 1 61) (.n 4 (.s 4
  21) (.s 1 3) (.g 12 14 4))) (.g 12 31 2)) (.s 23 23) (.g 2 23 2)) (.g 14 14 2)) (.s 3 25) (.g 25
  31 2)) (.g 28 28 2)) (.s 3 3) (.g 6 14 6)))) (.g 14 43 2))) (.g 2 12 2)) (.s 42 42) (.g 33 33
  2)) (.s 11 42) (.g 2 33 2)) (.g 12 12 2)) (.g 1 2 1)) (.n 32 (.n 42 (.n 65 (.n 84 (.s 42 42) (.n
  63 (.n 10 (.s 10 22) (.s 10 11) (.n 40 (.n 23 (.s 23 40) (.s 21 23) (.n 43 (.s 22 43) (.n 64 (.s
  22 42) (.s 21 43) (.g 23 23 2)) (.g 2 23 2))) (.s 40 44) (.g 10 12 2))) (.s 21 63) (.g 12 33 2))
  (.g 33 33 2)) (.s 21 44) (.g 14 33 2)) (.s 21 21) (.g 12 12 2)) (.s 11 21) (.g 2 12 2)) (.n 41
  (.n 63 (.s 22 41) (.n 60 (.n 19 (.s 19 22) (.s 19 44) (.n 4 (.n 56 (.s 4 56) (.n 53 (.n 49 (.s 4
  49) (.n 46 (.n 42 (.s 4 42) (.n 39 (.n 8 (.s 4 4) (.s 3 8) (.n 7 (.s 7 39) (.s 7 42) (.g 7 8
  2))) (.s 3 39) (.g 2 19 2)) (.g 12 12 2)) (.s 3 46) (.g 14 14 2)) (.g 12 19 2)) (.s 3 53) (.g 2
  33 2)) (.g 19 19 2)) (.n 1 (.n 42 (.s 1 41) (.n 39 (.n 46 (.n 40 (.s 1 39) (.s 4 40) (.n 8 (.n
  49 (.s 8 41) (.n 59 (.s 1 59) (.s 4 59) (.n 5 (.s 5 41) (.s 5 44) (.g 2 12 5))) (.g 12 19 2))
  (.s 3 8) (.g 8 14 2))) (.s 4 42) (.g 14 14 2)) (.s 3 39) (.g 2 19 2)) (.g 12 12 2)) (.s 1 3) (.g
  1 2 1)) (.n 52 (.n 74 (.s 22 52) (.s 11 63) (.g 19 19 4)) (.s 11 52) (.g 2 14 4)))) (.s 3 60)
  (.g 21 21 2)) (.g 12 33 2)) (.s 3 41) (.g 2 21 2))

def tree11_93_74 : Tree :=
  .n 14 (.n 8 (.s 8 14) (.s 3 8) (.n 88 (.n 7 (.s 7 7) (.n 28 (.s 14 14) (.n 4 (.n 84 (.s 4 84)
  (.n 10 (.s 4 10) (.s 3 7) (.n 92 (.s 4 88) (.n 18 (.s 4 14) (.s 7 11) (.n 46 (.n 42 (.s 4 42)
  (.s 42 42) (.n 6 (.n 16 (.s 6 16) (.s 16 28) (.g 8 16 2)) (.s 3 3) (.g 6 18 2))) (.s 46 46) (.g
  10 18 2))) (.g 10 10 8))) (.g 33 33 2)) (.s 3 4) (.n 55 (.n 77 (.s 22 55) (.n 41 (.s 14 41) (.s
  3 41) (.n 21 (.n 1 (.s 1 21) (.n 76 (.s 21 55) (.s 1 76) (.g 2 2 8)) (.g 1 4 4)) (.s 7 21) (.g 2
  21 2))) (.g 8 33 4)) (.s 11 44) (.g 4 33 2))) (.g 2 8 2)) (.g 7 8 2)) (.s 44 44) (.g 8 8 8)))
  (.s 3 11) (.n 12 (.n 34 (.s 12 22) (.n 6 (.s 6 6) (.s 3 3) (.n 10 (.s 10 12) (.s 10 34) (.n 78
  (.n 66 (.s 12 66) (.n 1 (.n 13 (.s 1 12) (.n 53 (.n 57 (.n 65 (.s 12 53) (.n 58 (.s 1 57) (.n 62
  (.n 61 (.s 1 61) (.s 3 58) (.g 10 33 2)) (.s 3 62) (.g 2 6 6)) (.g 2 2 6)) (.g 14 33 2)) (.s 13
  44) (.g 6 33 2)) (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.n 65 (.n 13 (.s 13 65) (.n 53 (.s 12 53)
  (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.s 1 65) (.g 14 33 2)) (.g 10 14 1)) (.g 2 10 6)) (.s 34
  44) (.g 10 14 6)))) (.g 2 14 2)) (.n 1 (.n 23 (.s 1 22) (.s 11 12) (.n 55 (.n 56 (.s 1 55) (.s
  12 44) (.n 15 (.n 24 (.n 46 (.s 22 24) (.n 34 (.n 43 (.n 19 (.s 15 19) (.n 65 (.s 22 43) (.s 19
  46) (.g 14 33 2)) (.g 19 19 2)) (.s 3 43) (.g 2 23 2)) (.s 12 34) (.g 2 14 2)) (.g 14 14 2)) (.s
  12 12) (.g 14 24 2)) (.s 3 12) (.g 15 23 2))) (.s 11 44) (.g 14 23 2))) (.s 1 11) (.g 1 14 2))
  tree11_93_73)

def tree11_93_75 : Tree :=
  .n 33 (.n 55 (.s 22 33) (.s 11 44) (.n 6 tree11_93_70 (.n 5 (.n 17 (.s 5 17) (.s 6 11) (.n 38
  (.s 5 33) (.s 6 38) (.n 3 (.n 10 (.s 5 5) (.n 4 (.n 18 (.s 4 18) (.n 1 (.s 1 3) (.s 1 10) (.n 7
  (.s 3 4) (.s 7 11) (.g 1 7 1))) (.g 2 18 2)) (.s 4 6) (.g 2 17 4)) (.g 10 10 2)) (.s 3 3) (.g 3
  17 2)))) (.s 5 6) (.g 5 5 5)) (.n 66 (.s 33 33) tree11_93_71 (.g 6 6 6)))) (.s 11 33) (.n 3 (.n
  5 tree11_93_72 (.n 6 (.s 3 3) (.s 5 6) (.n 4 (.n 26 (.s 4 22) (.n 13 (.n 9 (.s 4 9) (.n 53 (.n
  57 (.s 4 53) (.n 66 (.s 13 53) (.s 9 57) (.g 6 6 6)) (.g 6 33 2)) (.s 9 44) (.g 2 33 2)) (.g 6 9
  2)) (.s 13 13) (.g 2 13 2)) (.g 2 6 2)) (.n 9 (.n 13 (.s 9 13) (.n 57 (.n 66 (.s 9 57) (.n 53
  (.n 62 (.s 9 53) (.s 4 62) (.g 2 6 6)) (.s 13 53) (.g 2 33 2)) (.g 6 6 6)) (.s 13 44) (.g 6 33
  2)) (.g 2 13 2)) (.s 4 5) (.g 6 9 2)) (.n 55 (.n 58 (.s 3 55) (.n 53 (.n 75 (.s 22 53) (.n 64
  (.n 9 (.s 9 55) (.n 66 (.n 84 (.n 13 (.s 13 53) (.n 62 (.s 22 62) (.s 13 62) (.g 2 6 6)) (.g 2
  13 2)) (.s 9 75) (.g 33 33 2)) (.s 9 66) (.g 6 6 6)) (.g 6 9 2)) (.s 11 64) (.g 4 6 6)) (.g 6 33
  4)) (.s 5 53) (.g 2 33 2)) (.g 2 2 6)) (.s 11 44) (.g 4 33 2)))) (.n 55 (.n 25 (.s 3 22) (.n 52
  (.s 3 52) (.n 19 (.s 3 19) (.s 19 25) (.n 69 (.n 66 (.s 3 66) (.n 77 (.s 22 55) (.s 11 66) (.n
  26 (.n 27 (.n 13 (.s 13 13) (.n 53 (.s 26 27) (.s 13 53) (.g 2 33 2)) (.g 2 13 2)) (.s 25 27)
  (.g 5 27 5)) (.s 26 26) (.g 26 33 2))) (.g 2 19 5)) (.s 25 44) (.g 5 19 5))) (.g 2 5 5)) (.g 2 5
  2)) (.s 11 44) (.g 5 5 5))) tree11_93_74 (.g 3 3 3))

def tree11_93_76 : Tree :=
  .n 9 (.s 9 22) (.n 53 (.s 22 31) (.s 9 44) (.n 71 (.s 31 40) (.s 9 62) (.n 35 (.n 3 (.n 6 (.s 3
  3) (.n 38 (.s 3 35) (.s 6 38) (.g 2 18 2)) (.g 6 11 6)) (.n 47 (.n 82 (.s 35 47) (.n 38 (.n 73
  (.s 35 38) (.s 9 73) (.g 2 53 2)) (.s 38 44) (.g 2 18 2)) (.g 11 53 2)) (.s 3 44) (.g 11 18 2))
  (.n 5 (.s 5 35) (.n 13 (.s 13 22) (.n 39 (.n 8 (.s 8 31) (.s 5 8) (.g 8 18 3)) (.s 5 39) (.g 3
  18 2)) (.g 13 13 3)) (.g 3 5 5))) (.s 9 35) (.g 18 35 2)))) (.n 41 (.n 1 (.s 1 40) (.n 45 (.n 63
  (.s 22 41) (.s 1 62) (.n 43 (.n 4 (.s 4 41) (.n 3 (.s 3 40) (.s 1 3) (.g 18 18 3)) (.g 9 18 4))
  (.s 1 43) (.g 2 43 2))) (.s 1 44) (.g 9 18 2)) (.g 1 1 1)) (.n 85 (.n 45 (.s 40 45) (.n 1 (.n 21
  (.s 1 21) (.s 21 41) (.n 86 (.s 1 85) (.s 41 45) (.n 3 (.n 6 (.s 3 3) (.n 34 (.s 3 31) (.n 38
  (.n 7 (.s 7 31) (.s 7 34) (.g 2 21 7)) (.s 6 38) (.g 2 18 2)) (.g 34 34 2)) (.g 11 21 6)) (.s 3
  41) (.g 2 3 9)))) (.s 1 44) (.g 1 1 1)) (.g 9 18 2)) (.s 41 44) (.g 2 2 9)) (.n 61 (.n 21 (.s 21
  40) (.n 92 (.s 31 61) (.n 30 (.s 30 31) (.s 30 62) (.n 71 (.s 31 40) (.s 21 71) (.n 23 (.n 1 (.s
  1 22) (.n 45 (.s 22 23) (.s 1 44) (.g 9 18 2)) (.g 1 1 1)) (.s 21 23) (.g 23 30 2)))) (.g 2 9
  9)) (.g 2 21 2)) (.n 1 (.n 21 (.s 1 21) (.n 23 (.s 1 22) (.s 21 23) (.n 82 (.n 42 (.s 40 42) (.s
  21 21) (.n 83 (.s 1 82) (.s 21 62) (.g 23 42 2))) (.s 21 61) (.g 23 41 2))) (.g 2 21 2)) (.s 1
  61) (.g 1 1 1)) (.g 2 41 2)))

def tree11_93_77 : Tree :=
  .n 28 (.n 6 (.s 6 22) (.n 12 (.s 12 28) (.s 6 6) (.n 50 (.s 22 28) (.s 6 44) (.n 16 (.s 16 22)
  (.n 20 (.s 20 20) (.n 32 (.n 4 (.s 4 28) (.s 4 16) (.g 2 12 4)) (.s 16 16) (.g 2 12 2)) (.g 12
  20 2)) (.g 16 16 2)))) (.g 2 6 6)) (.n 16 (.s 16 22) (.s 16 28) (.n 8 (.n 14 (.s 8 14) (.s 14
  14) (.n 30 (.s 8 22) (.n 46 (.s 8 38) (.n 48 (.s 8 40) (.n 60 (.s 22 38) (.s 30 30) (.n 80 (.s
  40 40) (.n 34 (.n 6 (.s 6 34) (.n 42 (.s 8 34) (.s 6 42) (.g 2 42 2)) (.g 2 6 6)) (.s 34 46) (.g
  2 14 2)) (.g 2 60 2))) (.g 14 16 2)) (.g 14 14 2)) (.g 14 30 2))) (.n 36 (.n 20 (.s 20 20) (.s 8
  20) (.n 58 (.s 22 36) (.n 50 (.n 4 (.s 4 36) (.s 4 4) (.n 72 (.s 22 50) (.s 28 44) (.g 16 20
  4))) (.s 8 50) (.g 16 16 2)) (.g 20 20 2))) (.s 8 28) (.g 2 16 2)) (.n 88 (.n 76 (.s 38 38) (.n
  50 (.s 38 50) (.n 6 (.n 34 (.s 6 34) (.n 42 (.n 48 (.s 6 42) (.s 28 48) (.n 68 (.n 4 (.s 4 38)
  (.n 19 (.s 19 19) (.n 74 (.s 6 68) (.n 15 (.n 37 (.s 15 22) (.s 37 37) (.g 8 11 2)) (.s 4 15)
  (.g 15 15 2)) (.g 8 48 2)) (.g 11 19 2)) (.g 4 8 4)) (.s 34 34) (.g 2 48 2))) (.s 34 42) (.g 2
  42 2)) (.g 8 8 2)) (.s 6 44) (.g 2 6 6)) (.g 16 16 2)) (.g 2 2 8)) (.s 44 44) (.g 8 62 2)))) (.n
  16 (.s 16 22) (.n 8 (.n 48 (.s 8 40) (.n 60 (.s 22 38) (.s 16 44) (.n 14 (.s 8 14) (.n 32 (.s 8
  32) (.s 16 16) (.n 7 (.n 1 (.s 1 7) (.n 4 (.s 4 4) (.s 4 44) (.n 15 (.s 7 8) (.s 1 14) (.g 11 15
  4))) (.g 1 1 1)) (.s 7 7) (.g 7 7 2))) (.g 14 28 2))) (.g 2 28 2)) (.s 8 8) (.g 2 8 2)) (.g 16
  28 2))

def tree11_93_78 : Tree :=
  .n 66 (.n 33 (.s 33 33) (.n 88 (.s 22 66) (.s 33 55) (.n 8 (.s 4 4) (.n 52 (.s 4 48) (.s 8 44)
  (.n 32 (.n 18 (.s 4 18) (.n 64 (.s 32 32) (.n 31 (.n 1 (.s 1 31) (.n 17 (.s 17 31) (.s 1 17) (.g
  17 17 2)) (.g 1 1 1)) (.s 31 33) (.g 2 11 2)) (.g 2 64 2)) (.g 18 52 2)) (.s 8 32) (.g 2 32 2)))
  (.g 8 8 8))) (.g 33 33 2)) (.n 33 (.n 26 (.s 4 22) (.s 26 40) (.n 70 (.s 22 48) (.n 15 (.s 15
  33) (.s 15 40) (.n 35 (.n 31 (.s 4 31) (.n 13 (.s 13 22) (.s 13 31) (.n 57 (.s 22 35) (.n 24 (.s
  24 24) (.s 24 31) (.n 68 (.s 33 35) (.n 39 (.s 4 35) (.s 31 39) (.n 8 (.s 4 4) (.n 37 (.s 4 33)
  (.s 31 37) (.n 17 (.n 5 (.s 5 17) (.n 3 (.n 1 (.s 1 3) (.n 6 (.s 3 3) (.s 1 5) (.g 2 6 2)) (.g 1
  1 1)) (.s 3 5) (.g 3 3 2)) (.g 2 37 5)) (.s 17 40) (.g 2 17 2))) (.g 8 13 2))) (.g 24 26 2)))
  (.g 13 26 2))) (.g 2 11 2)) (.s 35 35) (.g 2 15 2))) (.g 26 26 2))) (.s 33 33) (.g 33 33 2)) (.n
  24 (.s 24 24) (.n 31 (.n 64 (.n 86 (.s 22 64) (.n 46 (.n 79 (.s 31 48) (.s 24 55) (.n 50 (.s 4
  46) (.n 6 (.n 16 (.s 6 16) (.s 16 24) (.n 5 (.n 36 (.s 5 31) (.s 36 50) (.g 2 16 2)) (.s 5 50)
  (.g 5 16 5))) (.s 6 44) (.g 6 6 6)) (.g 11 50 2))) (.s 40 46) (.g 2 46 2)) (.g 2 66 2)) (.s 24
  40) (.g 2 64 2)) (.s 24 31) (.g 2 11 2)) (.g 24 24 2))

def tree11_93_79 : Tree :=
  .n 84 (.n 80 (.s 4 80) (.s 40 40) (.n 88 (.s 4 84) (.s 44 44) (.n 8 (.s 4 4) (.n 5 (.n 1 (.s 1
  4) (.n 9 (.s 4 5) (.s 1 8) (.n 36 (.n 31 (.s 5 31) (.n 32 (.s 4 32) (.s 1 31) (.n 30 (.n 52 (.s
  22 30) (.s 8 44) (.g 2 32 2)) (.s 1 30) (.g 30 32 2))) (.g 2 11 2)) (.s 8 36) (.g 9 9 2))) (.g 1
  1 1)) (.n 35 (.n 13 (.s 13 22) (.s 5 8) (.n 49 (.s 35 49) (.s 5 44) (.g 13 49 2))) (.s 5 35) (.g
  35 35 2)) (.n 32 (.n 52 (.s 32 52) (.s 8 44) (.g 2 5 5)) (.s 8 32) (.g 11 32 5))) (.g 8 8 8))))
  (.s 40 44) (.n 55 (.n 33 (.s 22 33) (.n 77 (.s 22 55) (.s 33 44) (.n 7 (.n 48 (.s 7 48) (.n 8
  (.s 4 4) (.s 8 40) (.n 3 (.s 3 4) (.n 51 (.s 4 51) (.s 3 48) (.g 8 51 2)) (.g 2 3 8))) (.g 11 48
  2)) (.s 7 33) (.g 7 7 7))) (.g 33 33 2)) (.n 48 tree11_93_78 (.n 8 (.s 4 4) (.s 8 40) (.n 88 (.n
  92 (.s 4 88) (.s 44 48) (.n 18 (.s 4 18) (.n 66 (.s 22 66) (.s 18 48) (.g 8 66 2)) (.g 2 18 8)))
  (.s 40 48) (.g 8 8 8))) (.n 15 (.n 18 (.s 4 18) (.n 19 (.s 4 15) (.n 1 (.n 37 (.s 15 22) (.s 18
  19) (.n 5 (.s 1 4) (.n 21 (.s 1 21) (.s 19 21) (.n 45 (.n 60 (.s 15 45) (.s 5 55) (.g 21 21 2))
  (.s 5 40) (.g 21 45 2))) (.g 2 37 5))) (.s 1 18) (.g 1 1 1)) (.g 11 19 2)) (.g 18 48 2)) (.s 15
  40) (.g 15 15 2))) (.g 11 55 2))

def tree11_93_80 : Tree :=
  .n 9 (.n 31 (.s 9 22) (.n 13 (.s 9 13) (.s 13 31) (.n 62 (.n 53 (.s 9 53) (.n 71 (.s 9 62) (.s
  31 40) (.n 93 (.n 5 (.n 88 (.s 5 88) (.s 44 44) (.n 57 (.s 5 57) (.n 26 (.n 35 (.s 9 26) (.n 48
  (.s 22 26) (.n 7 (.n 6 (.n 33 (.s 7 26) (.n 68 (.s 6 62) (.s 33 35) (.g 2 68 2)) (.g 2 13 2))
  (.s 6 42) (.g 4 13 6)) (.s 7 35) (.g 4 4 7)) (.g 4 48 4)) (.g 4 13 2)) (.s 26 31) (.g 4 4 2))
  (.g 13 57 2))) (.n 26 (.n 35 (.s 9 26) (.s 5 35) (.g 4 13 2)) (.s 5 26) (.g 4 4 2)) (.g 13 13
  5)) (.s 40 53) (.g 4 71 2))) (.g 4 13 4)) (.s 31 31) (.g 13 13 4))) (.g 2 11 2)) (.n 31 (.n 51
  (.n 53 (.s 22 31) (.s 9 44) (.n 82 (.s 31 51) (.s 40 42) (.g 11 53 2))) (.s 9 42) (.g 4 11 4))
  (.s 9 31) (.g 2 11 2)) (.n 48 (.n 24 (.s 24 24) (.n 26 (.s 22 26) (.n 70 (.s 22 48) (.s 26 44)
  (.n 50 (.n 25 (.s 25 25) (.n 1 (.n 49 (.s 1 48) (.s 24 25) (.g 2 11 4)) (.s 1 24) (.g 1 1 1))
  (.g 9 25 4)) (.s 24 26) (.g 2 50 2))) (.g 4 4 2)) (.g 2 4 2)) (.n 24 (.n 92 (.n 1 (.n 21 (.s 1
  21) (.s 21 21) (.n 68 (.s 24 68) (.n 26 (.n 50 (.s 24 26) (.n 25 (.s 1 24) (.s 25 25) (.n 82 (.n
  86 (.n 41 (.s 41 41) (.n 85 (.s 1 85) (.s 41 44) (.g 2 2 9)) (.g 2 21 2)) (.s 42 44) (.g 25 25
  4)) (.s 40 42) (.g 21 25 4))) (.g 11 21 2)) (.s 26 42) (.g 4 4 2)) (.g 11 21 4))) (.n 47 (.n 45
  (.s 45 47) (.s 1 44) (.n 23 (.s 23 24) (.n 25 (.s 22 25) (.s 23 25) (.g 2 25 2)) (.g 4 23 2)))
  (.s 1 47) (.g 2 9 4)) (.g 1 1 1)) (.s 44 48) (.g 2 9 9)) (.s 24 24) (.g 2 4 2)) (.n 21 (.n 86
  (.n 1 (.s 1 21) (.n 43 (.s 21 22) (.s 1 42) (.n 65 (.s 21 65) (.n 23 (.n 63 (.s 23 63) (.n 19
  (.n 3 (.s 3 19) (.n 47 (.n 68 (.s 21 47) (.s 3 65) (.g 2 48 2)) (.s 3 44) (.g 2 9 4)) (.g 3 4
  4)) (.s 19 44) (.g 11 19 2)) (.g 2 43 2)) (.s 23 42) (.g 2 23 2)) (.g 4 43 2))) (.g 1 1 1)) (.s
  42 44) (.g 2 48 4)) (.s 21 21) (.g 9 21 2)))

def tree11_93_81 : Tree :=
  .n 40 (.n 62 (.s 22 40) (.n 31 (.n 18 (.s 18 22) (.s 18 44) tree11_93_76) (.s 31 31) (.g 2 11
  2)) (.n 38 tree11_93_77 (.n 6 (.n 82 (.n 42 (.s 40 42) (.n 76 (.s 6 76) (.s 38 38) (.n 88 (.s 6
  82) (.s 44 44) (.n 80 (.s 40 40) (.s 38 42) (.n 60 (.s 22 60) (.n 16 (.s 6 16) (.s 16 44) (.n 28
  (.s 6 22) (.n 46 (.s 6 40) (.n 56 (.n 8 (.n 18 (.s 18 22) (.s 18 28) (.n 26 (.s 26 56) (.n 4 (.s
  4 4) (.s 4 38) (.n 20 (.s 20 20) (.s 20 26) (.g 20 20 4))) (.g 18 26 2))) (.s 8 38) (.g 8 62 2))
  (.s 28 28) (.g 2 56 2)) (.g 16 46 2)) (.g 16 28 2))) (.g 2 60 2))))) (.g 2 42 2)) (.s 38 44) (.g
  2 62 2)) (.s 6 38) (.g 2 6 6)) (.n 18 (.s 18 22) (.n 9 (.n 31 (.s 9 22) (.n 49 (.s 9 40) (.s 18
  31) (.n 20 (.s 20 20) (.n 10 (.n 1 (.s 1 9) (.n 5 (.s 5 5) (.n 4 (.n 6 (.s 4 6) (.s 1 5) (.g 6
  38 2)) (.s 1 4) (.g 2 11 4)) (.g 2 2 5)) (.g 1 1 1)) (.s 10 10) (.g 10 10 2)) (.g 11 20 2))) (.g
  2 11 2)) (.s 9 9) (.g 9 11 2)) (.g 2 18 2)))) (.n 4 tree11_93_79 (.s 4 40) (.n 42 (.n 20 (.s 20
  22) (.s 20 20) (.n 84 (.s 42 42) (.s 40 44) (.n 64 (.s 22 42) (.n 24 (.n 46 (.s 22 24) (.n 18
  (.s 18 24) (.s 18 46) (.n 48 (.s 24 24) (.n 8 (.n 30 (.s 8 22) (.n 16 (.s 8 8) (.s 16 30) (.n 32
  (.s 8 24) (.s 32 32) (.g 16 32 4))) (.g 18 30 4)) (.s 8 40) (.g 4 8 8)) (.g 18 48 2))) (.g 20 46
  2)) (.s 24 40) (.g 2 4 2)) (.g 2 64 2)))) tree11_93_80 (.g 2 4 4))) (.g 11 11 2)

def tree11_93_82 : Tree :=
  .n 32 (.n 64 (.s 32 32) (.n 16 (.s 16 16) (.s 8 8) (.n 10 (.s 10 22) (.n 18 (.s 4 18) (.s 8 10)
  (.n 54 (.s 22 32) (.s 10 54) (.g 18 18 2))) (.g 10 16 2))) (.g 2 44 2)) (.n 24 (.n 64 (.n 40 (.s
  24 40) (.s 8 32) (.n 20 (.s 4 20) (.n 12 (.s 12 12) (.s 8 12) (.n 10 (.n 42 (.s 22 42) (.n 74
  (.s 10 64) (.s 32 42) (.g 12 44 2)) (.g 12 12 2)) (.s 10 10) (.g 10 12 2))) (.g 2 20 2))) (.s 32
  32) (.g 2 44 2)) (.s 8 24) (.g 2 24 2)) (.n 1 (.n 3 (.s 1 3) (.n 5 (.s 1 4) (.s 3 5) (.n 21 (.s
  1 21) (.n 13 (.n 9 (.s 4 9) (.n 12 (.s 1 12) (.s 3 9) (.g 2 12 2)) (.g 5 9 2)) (.s 8 13) (.g 13
  13 2)) (.g 5 21 2))) (.g 2 3 3)) (.n 7 (.n 3 (.s 3 4) (.n 11 (.s 4 7) (.s 3 8) (.n 15 (.s 7 15)
  (.n 12 (.n 24 (.s 12 12) (.n 14 (.s 7 7) (.s 1 14) (.n 34 (.s 12 22) (.n 31 (.n 43 (.s 12 31)
  (.n 40 (.n 52 (.s 12 40) (.n 76 (.n 64 (.s 12 64) (.n 61 (.n 18 (.s 4 18) (.s 3 15) (.n 68 (.s 7
  61) (.s 34 34) (.g 18 32 2))) (.s 3 61) (.g 11 32 2)) (.g 2 44 2)) (.s 24 52) (.g 14 44 2)) (.g
  2 32 2)) (.s 3 40) (.g 11 11 2)) (.g 11 14 2)) (.s 3 31) (.g 2 11 2)) (.g 2 14 2))) (.g 2 24 2))
  (.s 3 12) (.g 2 12 2)) (.g 11 15 2))) (.g 2 3 3)) (.s 1 7) (.g 7 7 2)) (.n 11 (.s 11 11) (.n 3
  (.n 25 (.s 3 22) (.n 33 (.n 55 (.s 22 33) (.n 19 (.s 3 19) (.s 8 11) (.n 30 (.s 3 30) (.s 25 30)
  (.g 2 19 1))) (.g 2 44 1)) (.s 8 25) (.g 2 33 1)) (.g 1 25 2)) (.s 3 8) (.g 3 32 1)) (.g 1 1
  1)))

def tree11_93_83 : Tree :=
  .n 32 (.n 24 (.s 8 24) (.n 64 (.s 32 32) (.n 40 (.s 8 32) (.s 24 40) (.n 20 (.n 12 (.s 8 12) (.s
  12 12) (.n 10 (.s 10 10) (.n 14 (.s 8 14) (.s 4 10) (.g 12 14 2)) (.g 10 12 2))) (.s 4 20) (.g 2
  20 2))) (.g 2 44 2)) (.g 2 24 2)) (.n 64 (.n 16 (.s 8 8) (.s 16 16) (.n 36 (.n 28 (.s 8 28) (.s
  4 28) (.n 5 (.n 10 (.s 5 5) (.n 13 (.s 5 8) (.n 14 (.s 8 14) (.s 4 10) (.n 3 (.s 3 5) (.s 3 10)
  (.g 3 14 3))) (.g 13 13 2)) (.g 10 16 2)) (.n 10 (.n 74 (.s 10 64) (.n 42 (.s 22 42) (.s 32 42)
  (.n 12 (.s 10 12) (.n 24 (.n 62 (.n 48 (.s 24 24) (.n 70 (.s 8 62) (.s 4 70) (.n 26 (.s 10 26)
  (.s 26 48) (.g 26 26 2))) (.g 2 28 2)) (.s 12 62) (.g 2 42 2)) (.s 12 12) (.g 2 24 2)) (.g 12 12
  2))) (.g 28 28 2)) (.s 5 5) (.g 10 16 2)) (.g 5 5 2))) (.s 4 32) (.g 2 16 2))) (.s 32 32) (.g 2
  44 2)) (.n 6 (.n 3 (.s 3 3) (.n 7 (.n 13 (.s 6 7) (.n 16 (.s 6 16) (.s 3 13) (.n 1 (.s 1 6) (.s
  1 3) (.n 26 (.n 20 (.s 6 20) (.n 33 (.s 7 26) (.s 13 20) (.g 2 33 1)) (.g 1 1 2)) (.s 13 13) (.g
  1 16 1)))) (.g 13 13 2)) (.s 3 4) (.g 7 7 2)) (.g 2 3 3)) (.n 12 (.n 24 (.s 12 12) (.n 10 (.s 10
  12) (.s 4 6) (.n 30 (.s 8 22) (.s 6 24) (.g 2 10 2))) (.g 2 24 2)) (.s 6 6) (.g 2 12 2)) (.n 30
  (.s 8 22) (.n 26 (.n 52 (.s 26 26) (.n 56 (.n 82 (.s 26 56) (.s 30 52) (.g 32 32 2)) (.s 4 52)
  (.g 6 32 2)) (.g 2 32 2)) (.s 4 26) (.g 2 6 2)) (.g 6 6 2)))

def tree11_93_84 : Tree :=
  .n 9 (.n 13 (.s 9 13) (.n 18 (.s 9 9) (.n 31 (.s 9 22) (.s 13 18) (.n 5 (.n 11 (.s 11 11) (.n 24
  (.n 14 (.s 5 9) (.s 4 14) (.n 12 (.s 12 12) (.n 46 (.s 22 24) (.n 1 (.n 64 (.n 40 (.s 24 40) (.n
  63 (.s 1 63) (.n 51 (.n 17 (.s 5 17) (.s 4 13) (.n 52 (.s 1 51) (.s 11 52) (.g 17 17 2))) (.s 11
  40) (.g 2 31 2)) (.g 14 31 2)) (.g 8 14 2)) (.s 18 46) (.g 2 44 2)) (.s 1 11) (.g 8 14 1)) (.g
  14 14 2)) (.g 12 14 2))) (.s 11 13) (.g 2 24 2)) (.g 2 11 2)) (.s 5 13) (.g 5 8 2))) (.g 8 18
  2)) (.g 13 13 2)) (.n 13 (.n 18 (.n 5 (.s 5 13) (.s 4 5) (.n 31 (.s 13 18) (.n 35 (.s 13 22) (.s
  4 31) (.n 40 (.s 18 22) (.s 9 31) (.n 11 (.s 11 11) (.n 15 (.n 3 (.s 3 15) (.n 28 (.s 13 15) (.s
  3 28) (.g 2 8 2)) (.g 3 5 3)) (.s 4 11) (.g 2 15 2)) (.g 11 11 2)))) (.g 5 8 2))) (.s 9 9) (.g 8
  18 2)) (.s 4 9) (.g 13 13 2)) (.n 35 (.n 13 (.s 13 22) (.n 70 (.s 35 35) (.n 17 (.n 83 (.n 18
  (.s 17 18) (.n 34 (.s 17 17) (.n 36 (.n 57 (.s 22 35) (.s 13 57) (.n 30 (.n 31 (.n 66 (.s 17 66)
  (.s 4 66) (.n 6 (.s 6 30) (.n 3 (.n 28 (.s 3 28) (.s 6 28) (.g 2 8 2)) (.s 3 3) (.g 8 9 3)) (.g
  6 6 6))) (.s 13 18) (.g 8 31 2)) (.s 4 30) (.g 9 30 2))) (.s 18 18) (.g 9 9 2)) (.g 8 8 2)) (.g
  8 18 2)) (.s 13 70) (.g 2 9 8)) (.s 4 13) (.g 9 17 2)) (.g 8 44 2)) (.g 13 13 2)) (.n 70 (.n 92
  (.s 22 70) (.n 88 (.n 18 (.s 18 70) (.n 17 (.n 36 (.n 71 (.s 17 71) (.n 39 (.s 17 22) (.s 4 35)
  (.n 19 (.s 17 19) (.n 90 (.n 53 (.s 17 36) (.s 18 35) (.n 73 (.s 17 73) (.s 19 73) (.g 2 53 2)))
  (.s 19 71) (.g 9 9 8)) (.g 2 19 2))) (.g 9 44 2)) (.s 18 18) (.g 9 9 2)) (.s 17 18) (.g 9 17 2))
  (.g 8 18 2)) (.s 4 88) (.g 8 8 8)) (.g 2 9 9)) (.s 35 35) (.g 8 44 2)) (.g 8 9 2))

def tree11_93_85 : Tree :=
  .n 10 (.n 5 (.s 5 5) (.n 1 (.s 1 10) (.s 1 5) (.n 12 (.n 20 (.s 10 10) (.n 21 (.s 10 11) (.n 13
  (.n 54 (.s 10 44) (.s 21 33) (.n 3 (.s 3 10) (.s 3 3) (.n 25 (.s 12 13) (.s 5 20) (.g 2 25 3))))
  (.s 13 20) (.g 2 2 1)) (.g 1 2 2)) (.g 1 1 2)) (.s 6 6) (.g 1 2 1))) (.g 5 5 5)) (.n 5 (.n 16
  (.s 5 11) (.s 6 10) (.n 39 (.s 5 39) (.s 6 33) (.n 1 (.n 4 (.s 1 4) (.s 4 6) (.n 3 (.n 12 (.s 1
  11) (.s 6 6) (.n 32 (.n 21 (.s 11 21) (.n 35 (.s 3 32) (.n 15 (.n 25 (.n 17 (.s 15 17) (.n 7 (.s
  7 25) (.s 7 10) (.g 7 12 4)) (.g 4 17 2)) (.s 10 25) (.g 12 25 2)) (.s 6 15) (.g 4 15 4)) (.g 2
  35 2)) (.g 16 21 2)) (.s 10 22) (.g 2 12 2))) (.s 3 3) (.g 3 16 4))) (.n 21 (.n 23 (.s 21 23)
  (.s 1 22) (.n 3 (.n 43 (.n 14 (.s 3 11) (.n 36 (.n 57 (.s 21 36) (.n 35 (.n 32 (.s 3 32) (.s 1
  32) (.n 7 (.s 7 36) (.s 1 6) (.g 7 7 2))) (.s 22 35) (.g 2 35 2)) (.g 16 23 2)) (.s 14 22) (.g 2
  16 2)) (.g 14 23 2)) (.s 10 33) (.g 2 23 2)) (.s 3 3) (.g 2 3 2))) (.s 1 21) (.g 16 21 2)) (.n
  12 (.n 23 (.s 11 12) (.s 10 23) (.g 23 23 1)) (.s 6 6) (.g 1 2 1))))) (.s 5 5) (.g 5 5 5)) (.n
  27 (.n 38 (.s 11 27) (.n 5 (.n 16 (.s 5 11) (.s 6 16) (.n 71 (.s 27 44) (.s 33 38) (.n 32 (.s 5
  27) (.s 6 32) (.n 3 (.n 12 (.n 30 (.s 3 27) (.n 7 (.s 5 7) (.n 36 (.n 39 (.s 3 36) (.s 6 33) (.n
  14 (.s 3 11) (.s 7 7) (.g 14 39 2))) (.s 6 30) (.g 2 16 2)) (.g 7 7 2)) (.g 2 10 2)) (.s 6 6)
  (.g 2 12 2)) (.s 3 3) (.g 2 3 3))))) (.s 5 33) (.g 5 5 5)) (.g 10 10 2)) (.s 6 27) (.g 10 27 2))

def tree11_93_86 : Tree :=
  .n 4 (.n 62 (.s 4 62) (.n 31 (.n 35 (.s 4 31) (.n 40 (.s 4 40) (.s 22 40) (.n 20 (.s 11 20) (.n
  27 (.s 4 27) (.s 27 35) (.n 10 (.n 7 (.s 4 7) (.n 5 (.s 5 5) (.n 26 (.n 30 (.s 4 26) (.s 5 30)
  (.g 6 6 2)) (.s 7 26) (.g 2 6 2)) (.g 5 5 5)) (.g 2 7 2)) (.s 10 10) (.g 10 27 2))) (.g 2 20
  2))) (.g 2 35 2)) (.s 31 31) (.g 6 31 2)) (.g 2 6 6)) (.n 26 (.n 37 (.s 11 26) (.s 4 33) (.n 13
  (.s 13 13) (.n 92 (.s 26 66) (.n 35 (.n 79 (.s 35 44) (.s 13 79) (.g 6 55 2)) (.s 13 22) (.g 2
  35 2)) (.g 37 37 2)) (.g 6 13 2))) (.s 4 22) (.g 2 6 2)) (.n 13 (.n 24 (.s 11 13) (.n 26 (.s 13
  13) (.n 31 (.s 13 31) (.n 46 (.n 48 (.n 5 (.n 62 (.n 64 (.n 35 (.s 11 35) (.n 75 (.s 11 64) (.n
  42 (.n 40 (.n 53 (.s 5 48) (.s 22 31) (.n 29 (.s 11 29) (.n 58 (.n 60 (.n 30 (.s 30 30) (.n 15
  (.n 28 (.s 13 15) (.n 57 (.s 5 57) (.s 22 35) (.n 1 (.n 37 (.s 5 37) (.n 59 (.s 1 58) (.s 22 37)
  (.n 3 (.n 21 (.s 21 21) (.n 39 (.s 1 39) (.n 51 (.s 3 48) (.s 21 30) (.n 71 (.s 5 66) (.n 61 (.s
  1 60) (.s 22 39) (.n 41 (.s 1 40) (.s 30 41) (.g 2 41 2))) (.g 2 51 2))) (.g 2 39 2)) (.g 2 21
  4)) (.s 3 26) (.g 2 3 6))) (.g 2 37 2)) (.s 1 28) (.g 1 2 6))) (.g 4 6 2)) (.s 15 15) (.g 2 15
  4)) (.g 6 6 2)) (.s 29 31) (.g 2 4 6)) (.s 29 29) (.g 2 2 6)) (.g 6 29 2))) (.s 35 40) (.g 2 2
  4)) (.s 33 42) (.g 2 4 4)) (.g 2 55 2)) (.g 2 35 2)) (.s 31 33) (.g 4 6 6)) (.s 31 31) (.g 2 6
  6)) (.s 5 26) (.g 4 6 5)) (.s 22 26) (.g 6 6 4)) (.s 22 24) (.g 4 6 4)) (.g 6 31 2)) (.g 2 6 2))
  (.g 2 4 2)) (.n 35 (.n 46 (.s 11 35) (.s 13 33) (.g 4 6 4)) (.s 13 22) (.g 2 35 2)) (.g 6 13 4))

def tree11_93_87 : Tree :=
  .n 21 (.n 32 (.s 11 21) (.n 42 (.s 21 21) (.n 65 (.s 21 44) (.n 84 (.n 63 (.s 21 63) (.n 10 (.s
  10 11) (.s 10 22) (.n 40 (.s 40 44) (.n 23 (.s 21 23) (.s 23 40) (.n 43 (.n 64 (.s 21 43) (.s 22
  42) (.g 23 23 2)) (.s 22 43) (.g 2 23 2))) (.g 10 12 2))) (.g 12 33 2)) (.s 42 42) (.g 33 33 2))
  (.g 14 33 2)) (.g 12 12 2)) (.g 2 12 2)) (.n 1 (.n 42 (.n 53 (.s 11 42) (.n 84 (.s 42 42) (.n 32
  (.n 43 (.s 1 42) (.s 21 22) (.n 75 (.n 31 (.s 1 31) (.s 22 31) (.n 74 (.s 1 74) (.s 21 53) (.n 6
  (.s 3 3) (.n 28 (.n 25 (.s 3 25) (.n 46 (.n 23 (.s 23 23) (.n 61 (.n 62 (.s 1 61) (.s 22 62) (.n
  4 (.s 1 3) (.s 4 21) (.g 12 14 4))) (.s 23 61) (.g 12 31 2)) (.g 2 23 2)) (.s 21 25) (.g 14 14
  2)) (.g 25 31 2)) (.s 6 22) (.g 28 28 2)) (.g 6 14 6)))) (.s 22 53) (.g 14 43 2))) (.s 21 32)
  (.g 2 12 2)) (.g 33 33 2)) (.g 2 33 2)) (.s 21 21) (.g 12 12 2)) (.s 1 21) (.g 1 2 1)) (.n 41
  (.s 3 41) (.n 63 (.n 60 (.s 3 60) (.n 19 (.s 19 44) (.s 19 22) (.n 4 (.n 1 (.s 1 3) (.n 42 (.n
  39 (.s 3 39) (.n 46 (.s 4 42) (.n 40 (.s 4 40) (.s 1 39) (.n 8 (.s 3 8) (.n 49 (.n 59 (.s 4 59)
  (.s 1 59) (.n 5 (.s 5 44) (.s 5 41) (.g 2 12 5))) (.s 8 41) (.g 12 19 2)) (.g 8 14 2))) (.g 14
  14 2)) (.g 2 19 2)) (.s 1 41) (.g 12 12 2)) (.g 1 2 1)) (.n 56 (.n 53 (.s 3 53) (.n 49 (.n 46
  (.s 3 46) (.n 42 (.n 39 (.s 3 39) (.n 8 (.s 3 8) (.s 4 4) (.n 7 (.s 7 42) (.s 7 39) (.g 7 8 2)))
  (.g 2 19 2)) (.s 4 42) (.g 12 12 2)) (.g 14 14 2)) (.s 4 49) (.g 12 19 2)) (.g 2 33 2)) (.s 4
  56) (.g 19 19 2)) (.n 52 (.s 11 52) (.n 74 (.s 11 63) (.s 22 52) (.g 19 19 4)) (.g 2 14 4))))
  (.g 21 21 2)) (.s 22 41) (.g 12 33 2)) (.g 2 21 2))

def tree11_93_88 : Tree :=
  .n 14 (.s 3 11) (.n 8 (.s 3 8) (.s 8 14) (.n 7 (.n 28 (.n 88 (.s 44 44) (.n 4 (.s 3 4) (.n 84
  (.n 10 (.s 3 7) (.s 4 10) (.n 92 (.n 18 (.s 7 11) (.s 4 14) (.n 46 (.s 46 46) (.n 42 (.s 42 42)
  (.s 4 42) (.n 6 (.s 3 3) (.n 16 (.s 16 28) (.s 6 16) (.g 8 16 2)) (.g 6 18 2))) (.g 10 18 2)))
  (.s 4 88) (.g 10 10 8))) (.s 4 84) (.g 33 33 2)) (.n 55 (.s 11 44) (.n 77 (.n 41 (.s 3 41) (.s
  14 41) (.n 21 (.s 7 21) (.n 1 (.n 76 (.s 1 76) (.s 21 55) (.g 2 2 8)) (.s 1 21) (.g 1 4 4)) (.g
  2 21 2))) (.s 22 55) (.g 8 33 4)) (.g 4 33 2))) (.g 8 8 8)) (.s 14 14) (.g 2 8 2)) (.s 7 7) (.g
  7 8 2))) (.n 12 (.n 1 (.s 1 11) (.n 23 (.s 11 12) (.s 1 22) (.n 55 (.s 11 44) (.n 56 (.s 12 44)
  (.s 1 55) (.n 15 (.s 3 12) (.n 24 (.s 12 12) (.n 46 (.n 34 (.s 12 34) (.n 43 (.s 3 43) (.n 19
  (.n 65 (.s 19 46) (.s 22 43) (.g 14 33 2)) (.s 15 19) (.g 19 19 2)) (.g 2 23 2)) (.g 2 14 2))
  (.s 22 24) (.g 14 14 2)) (.g 14 24 2)) (.g 15 23 2))) (.g 14 23 2))) (.g 1 14 2)) (.n 34 (.n 6
  (.s 3 3) (.s 6 6) (.n 10 (.s 10 34) (.s 10 12) (.n 78 (.s 34 44) (.n 66 (.n 1 (.n 65 (.s 1 65)
  (.n 13 (.n 53 (.s 13 53) (.s 12 53) (.g 2 33 2)) (.s 13 65) (.g 2 13 2)) (.g 14 33 2)) (.n 13
  (.n 53 (.s 13 53) (.n 57 (.s 13 44) (.n 65 (.n 58 (.n 62 (.s 3 62) (.n 61 (.s 3 58) (.s 1 61)
  (.g 10 33 2)) (.g 2 6 6)) (.s 1 57) (.g 2 2 6)) (.s 12 53) (.g 14 33 2)) (.g 6 33 2)) (.g 2 33
  2)) (.s 1 12) (.g 2 13 2)) (.g 10 14 1)) (.s 12 66) (.g 2 10 6)) (.g 10 14 6)))) (.s 12 22) (.g
  2 14 2)) tree11_93_87)

def tree11_93_89 : Tree :=
  .n 88 (.s 44 44) (.n 6 (.n 17 (.s 6 11) (.s 5 17) (.n 8 (.n 52 (.s 8 44) (.n 36 (.s 8 36) (.s 36
  52) (.n 55 (.s 11 44) (.s 3 52) (.n 4 (.s 4 4) (.n 1 (.n 9 (.s 1 8) (.s 4 5) (.g 9 9 2)) (.s 1
  3) (.g 1 17 2)) (.g 4 33 2)))) (.g 17 17 2)) (.s 3 5) (.n 91 (.n 85 (.s 6 85) (.s 3 85) (.n 50
  (.s 6 44) (.n 53 (.n 9 (.s 9 44) (.n 59 (.s 6 53) (.s 9 50) (.g 8 33 2)) (.g 2 2 9)) (.s 3 50)
  (.g 2 33 2)) (.g 17 50 2))) (.s 3 88) (.g 2 17 8)))) (.s 3 3) (.n 66 (.n 93 (.n 27 (.s 27 66)
  (.s 5 22) (.n 83 (.n 72 (.s 11 72) (.n 17 (.s 17 66) (.s 5 17) (.n 77 (.s 11 66) (.s 5 72) (.g 6
  17 6))) (.g 27 27 2)) (.s 5 83) (.g 2 27 6))) (.s 5 88) (.g 6 33 6)) (.s 22 66) (.g 6 6 6))) (.n
  8 (.n 19 (.s 8 11) (.s 3 19) (.n 4 (.s 4 4) (.n 1 (.n 7 (.s 1 7) (.s 3 4) (.n 18 (.n 27 (.n 35
  (.s 8 27) (.n 70 (.n 9 (.s 1 8) (.s 4 5) (.n 16 (.s 8 8) (.n 29 (.s 11 18) (.n 81 (.s 11 70) (.n
  51 (.n 34 (.n 85 (.s 34 51) (.s 4 81) (.g 2 2 9)) (.s 5 29) (.g 7 9 2)) (.s 16 35) (.g 19 51 2))
  (.g 9 9 7)) (.g 2 9 2)) (.g 9 16 7))) (.s 35 35) (.g 19 33 2)) (.g 35 35 2)) (.s 5 22) (.g 2 7
  2)) (.s 4 18) (.g 7 18 7))) (.s 1 3) (.n 6 (.n 52 (.s 8 44) (.n 14 (.s 6 8) (.n 38 (.s 6 38) (.s
  14 38) (.g 1 19 2)) (.g 1 14 2)) (.g 1 33 2)) (.s 3 3) (.g 1 33 6))) (.g 19 33 4))) (.s 3 5) (.g
  8 8 8))

def tree11_93_90 : Tree :=
  .n 33 (.s 11 33) (.n 55 (.s 11 44) (.s 22 33) (.n 6 (.n 5 (.s 5 6) (.n 17 (.s 6 11) (.s 5 17)
  (.n 38 (.s 6 38) (.s 5 33) (.n 10 (.n 3 (.s 3 3) (.n 4 (.s 4 6) (.n 18 (.n 1 (.s 1 10) (.s 1 3)
  (.n 7 (.s 7 11) (.s 3 4) (.g 1 7 1))) (.s 4 18) (.g 2 18 2)) (.g 2 17 4)) (.g 3 17 2)) (.s 5 5)
  (.g 10 10 2)))) (.g 5 5 5)) tree11_93_85 (.n 66 tree11_93_86 (.s 33 33) (.g 6 6 6)))) (.n 3
  tree11_93_88 (.n 5 (.n 6 (.s 5 6) (.s 3 3) (.n 4 (.n 9 (.s 4 5) (.n 13 (.n 57 (.s 13 44) (.n 66
  (.n 53 (.s 13 53) (.n 62 (.s 4 62) (.s 9 53) (.g 2 6 6)) (.g 2 33 2)) (.s 9 57) (.g 6 6 6)) (.g
  6 33 2)) (.s 9 13) (.g 2 13 2)) (.g 6 9 2)) (.n 26 (.n 13 (.s 13 13) (.n 9 (.n 53 (.s 9 44) (.n
  57 (.n 66 (.s 9 57) (.s 13 53) (.g 6 6 6)) (.s 4 53) (.g 6 33 2)) (.g 2 33 2)) (.s 4 9) (.g 6 9
  2)) (.g 2 13 2)) (.s 4 22) (.g 2 6 2)) (.n 55 (.s 11 44) (.n 58 (.n 53 (.s 5 53) (.n 75 (.n 64
  (.s 11 64) (.n 9 (.n 66 (.s 9 66) (.n 84 (.s 9 75) (.n 13 (.n 62 (.s 13 62) (.s 22 62) (.g 2 6
  6)) (.s 13 53) (.g 2 13 2)) (.g 33 33 2)) (.g 6 6 6)) (.s 9 55) (.g 6 9 2)) (.g 4 6 6)) (.s 22
  53) (.g 6 33 4)) (.g 2 33 2)) (.s 3 55) (.g 2 2 6)) (.g 4 33 2)))) tree11_93_89 (.n 25 (.n 55
  (.s 11 44) (.n 52 (.n 19 (.s 19 25) (.s 3 19) (.n 69 (.s 25 44) (.n 66 (.n 77 (.s 11 66) (.s 22
  55) (.n 26 (.s 26 26) (.n 27 (.s 25 27) (.n 13 (.n 53 (.s 13 53) (.s 26 27) (.g 2 33 2)) (.s 13
  13) (.g 2 13 2)) (.g 5 27 5)) (.g 26 33 2))) (.s 3 66) (.g 2 19 5)) (.g 5 19 5))) (.s 3 52) (.g
  2 5 5)) (.g 5 5 5)) (.s 3 22) (.g 2 5 2))) (.g 3 3 3))

def tree11_93_91 : Tree :=
  .n 66 (.n 33 (.s 33 33) (.n 26 (.s 26 40) (.s 4 22) (.n 70 (.n 15 (.s 15 40) (.s 15 33) (.n 35
  (.s 35 35) (.n 31 (.n 13 (.s 13 31) (.s 13 22) (.n 57 (.n 24 (.s 24 31) (.s 24 24) (.n 68 (.n 39
  (.s 31 39) (.s 4 35) (.n 8 (.n 37 (.s 31 37) (.s 4 33) (.n 17 (.s 17 40) (.n 5 (.n 3 (.s 3 5)
  (.n 1 (.n 6 (.s 1 5) (.s 3 3) (.g 2 6 2)) (.s 1 3) (.g 1 1 1)) (.g 3 3 2)) (.s 5 17) (.g 2 37
  5)) (.g 2 17 2))) (.s 4 4) (.g 8 13 2))) (.s 33 35) (.g 24 26 2))) (.s 22 35) (.g 13 26 2))) (.s
  4 31) (.g 2 11 2)) (.g 2 15 2))) (.s 22 48) (.g 26 26 2))) (.g 33 33 2)) (.n 33 (.n 88 (.s 33
  55) (.s 22 66) (.n 8 (.n 52 (.s 8 44) (.s 4 48) (.n 18 (.n 32 (.s 8 32) (.n 64 (.n 31 (.s 31 33)
  (.n 1 (.n 17 (.s 1 17) (.s 17 31) (.g 17 17 2)) (.s 1 31) (.g 1 1 1)) (.g 2 11 2)) (.s 32 32)
  (.g 2 64 2)) (.g 2 32 2)) (.s 4 18) (.g 18 52 2))) (.s 4 4) (.g 8 8 8))) (.s 33 33) (.g 33 33
  2)) (.n 24 (.n 31 (.s 24 31) (.n 64 (.s 24 40) (.n 33 (.n 86 (.n 46 (.s 40 46) (.n 79 (.s 24 55)
  (.s 31 48) (.n 50 (.n 6 (.s 6 44) (.n 37 (.n 16 (.s 16 24) (.s 6 16) (.n 32 (.n 5 (.s 5 32) (.n
  1 (.s 1 32) (.s 1 4) (.g 1 1 1)) (.g 5 16 5)) (.s 32 32) (.g 16 32 2))) (.s 6 31) (.g 11 37 2))
  (.g 6 6 6)) (.s 4 46) (.g 11 50 2))) (.g 2 46 2)) (.s 22 64) (.g 2 66 2)) (.s 31 33) (.g 33 33
  2)) (.g 2 64 2)) (.g 2 11 2)) (.s 24 24) (.g 24 24 2))

def tree11_93_92 : Tree :=
  .n 84 (.s 40 44) (.n 80 (.s 40 40) (.s 4 80) (.n 88 (.s 44 44) (.s 4 84) (.n 8 (.n 5 (.n 35 (.s
  5 35) (.n 13 (.s 5 8) (.s 13 22) (.n 49 (.s 5 44) (.s 35 49) (.g 13 49 2))) (.g 35 35 2)) (.n 1
  (.n 9 (.s 1 8) (.s 4 5) (.n 36 (.s 8 36) (.n 31 (.n 32 (.s 1 31) (.s 4 32) (.n 30 (.s 1 30) (.n
  52 (.s 8 44) (.s 22 30) (.g 2 32 2)) (.g 30 32 2))) (.s 5 31) (.g 2 11 2)) (.g 9 9 2))) (.s 1 4)
  (.g 1 1 1)) (.n 32 (.s 8 32) (.n 52 (.s 8 44) (.s 32 52) (.g 2 5 5)) (.g 11 32 5))) (.s 4 4) (.g
  8 8 8)))) (.n 55 (.n 48 (.n 8 (.s 8 40) (.s 4 4) (.n 88 (.s 40 48) (.n 92 (.s 44 48) (.s 4 88)
  (.n 18 (.n 66 (.s 18 48) (.s 22 66) (.g 8 66 2)) (.s 4 18) (.g 2 18 8))) (.g 8 8 8)))
  tree11_93_91 (.n 18 (.n 15 (.s 15 40) (.n 19 (.n 1 (.s 1 18) (.n 37 (.s 18 19) (.s 15 22) (.n 5
  (.n 21 (.s 19 21) (.s 1 21) (.n 45 (.s 5 40) (.n 60 (.s 5 55) (.s 15 45) (.g 21 21 2)) (.g 21 45
  2))) (.s 1 4) (.g 2 37 5))) (.g 1 1 1)) (.s 4 15) (.g 11 19 2)) (.g 15 15 2)) (.s 4 18) (.g 18
  48 2))) (.n 33 (.n 77 (.s 33 44) (.s 22 55) (.n 7 (.s 7 33) (.n 48 (.n 8 (.s 8 40) (.s 4 4) (.n
  3 (.n 51 (.s 3 48) (.s 4 51) (.g 8 51 2)) (.s 3 4) (.g 2 3 8))) (.s 7 48) (.g 11 48 2)) (.g 7 7
  7))) (.s 22 33) (.g 33 33 2)) (.g 11 55 2))

def tree11_93_93 : Tree :=
  .n 9 (.n 31 (.s 9 31) (.n 51 (.s 9 42) (.n 53 (.s 9 44) (.s 22 31) (.n 82 (.s 40 42) (.s 31 51)
  (.g 11 53 2))) (.g 4 11 4)) (.g 2 11 2)) (.n 31 (.n 13 (.s 13 31) (.s 9 13) (.n 62 (.s 31 31)
  (.n 53 (.n 71 (.s 31 40) (.s 9 62) (.n 93 (.s 40 53) (.n 5 (.n 26 (.s 5 26) (.n 35 (.s 5 35) (.s
  9 26) (.g 4 13 2)) (.g 4 4 2)) (.n 88 (.s 44 44) (.s 5 88) (.n 57 (.n 26 (.s 26 31) (.n 35 (.n
  48 (.n 7 (.s 7 35) (.n 6 (.s 6 42) (.n 33 (.n 68 (.s 33 35) (.s 6 62) (.g 2 68 2)) (.s 7 26) (.g
  2 13 2)) (.g 4 13 6)) (.g 4 4 7)) (.s 22 26) (.g 4 48 4)) (.s 9 26) (.g 4 13 2)) (.g 4 4 2)) (.s
  5 57) (.g 13 57 2))) (.g 13 13 5)) (.g 4 71 2))) (.s 9 53) (.g 4 13 4)) (.g 13 13 4))) (.s 9 22)
  (.g 2 11 2)) (.n 48 (.n 24 (.s 24 24) (.n 92 (.s 44 48) (.n 1 (.n 47 (.s 1 47) (.n 45 (.s 1 44)
  (.s 45 47) (.n 23 (.n 25 (.s 23 25) (.s 22 25) (.g 2 25 2)) (.s 23 24) (.g 4 23 2))) (.g 2 9 4))
  (.n 21 (.s 21 21) (.s 1 21) (.n 68 (.n 26 (.s 26 42) (.n 50 (.n 25 (.s 25 25) (.s 1 24) (.n 82
  (.s 40 42) (.n 86 (.s 42 44) (.n 41 (.n 85 (.s 41 44) (.s 1 85) (.g 2 2 9)) (.s 41 41) (.g 2 21
  2)) (.g 25 25 4)) (.g 21 25 4))) (.s 24 26) (.g 11 21 2)) (.g 4 4 2)) (.s 24 68) (.g 11 21 4)))
  (.g 1 1 1)) (.g 2 9 9)) (.g 2 4 2)) (.n 24 (.n 26 (.n 70 (.s 26 44) (.s 22 48) (.n 50 (.s 24 26)
  (.n 25 (.n 1 (.s 1 24) (.n 49 (.s 24 25) (.s 1 48) (.g 2 11 4)) (.g 1 1 1)) (.s 25 25) (.g 9 25
  4)) (.g 2 50 2))) (.s 22 26) (.g 4 4 2)) (.s 24 24) (.g 2 4 2)) (.n 21 (.s 21 21) (.n 86 (.s 42
  44) (.n 1 (.n 43 (.s 1 42) (.s 21 22) (.n 65 (.n 23 (.s 23 42) (.n 63 (.n 19 (.s 19 44) (.n 3
  (.n 47 (.s 3 44) (.n 68 (.s 3 65) (.s 21 47) (.g 2 48 2)) (.g 2 9 4)) (.s 3 19) (.g 3 4 4)) (.g
  11 19 2)) (.s 23 63) (.g 2 43 2)) (.g 2 23 2)) (.s 21 65) (.g 4 43 2))) (.s 1 21) (.g 1 1 1))
  (.g 2 48 4)) (.g 9 21 2)))

def tree11_93_94 : Tree :=
  .n 9 (.n 53 (.s 9 44) (.s 22 31) (.n 71 (.s 9 62) (.s 31 40) (.n 35 (.s 9 35) (.n 3 (.n 47 (.s 3
  44) (.n 82 (.n 38 (.s 38 44) (.n 73 (.s 9 73) (.s 35 38) (.g 2 53 2)) (.g 2 18 2)) (.s 35 47)
  (.g 11 53 2)) (.g 11 18 2)) (.n 6 (.n 38 (.s 6 38) (.s 3 35) (.g 2 18 2)) (.s 3 3) (.g 6 11 6))
  (.n 5 (.n 13 (.n 39 (.s 5 39) (.n 8 (.s 5 8) (.s 8 31) (.g 8 18 3)) (.g 3 18 2)) (.s 13 22) (.g
  13 13 3)) (.s 5 35) (.g 3 5 5))) (.g 18 35 2)))) (.s 9 22) (.n 41 (.n 85 (.s 41 44) (.n 45 (.n 1
  (.s 1 44) (.n 21 (.s 21 41) (.s 1 21) (.n 86 (.s 41 45) (.s 1 85) (.n 3 (.s 3 41) (.n 6 (.n 34
  (.n 38 (.s 6 38) (.n 7 (.s 7 34) (.s 7 31) (.g 2 21 7)) (.g 2 18 2)) (.s 3 31) (.g 34 34 2)) (.s
  3 3) (.g 11 21 6)) (.g 2 3 9)))) (.g 1 1 1)) (.s 40 45) (.g 9 18 2)) (.g 2 2 9)) (.n 1 (.n 45
  (.s 1 44) (.n 63 (.s 1 62) (.s 22 41) (.n 4 (.n 5 (.s 1 4) (.s 5 40) (.g 9 9 5)) (.s 4 41) (.g 9
  18 4))) (.g 9 18 2)) (.s 1 40) (.g 1 1 1)) (.n 61 (.n 1 (.s 1 61) (.n 21 (.n 23 (.s 21 23) (.s 1
  22) (.n 82 (.s 21 61) (.n 42 (.s 21 21) (.s 40 42) (.n 83 (.s 21 62) (.s 1 82) (.g 23 42 2)))
  (.g 23 41 2))) (.s 1 21) (.g 2 21 2)) (.g 1 1 1)) (.n 21 (.n 92 (.n 30 (.s 30 62) (.s 30 31) (.n
  71 (.s 21 71) (.s 31 40) (.n 23 (.s 21 23) (.n 1 (.n 45 (.s 1 44) (.s 22 23) (.g 9 18 2)) (.s 1
  22) (.g 1 1 1)) (.g 23 30 2)))) (.s 31 61) (.g 2 9 9)) (.s 21 40) (.g 2 21 2)) (.g 2 41 2)))

def tree11_93_95 : Tree :=
  .n 28 (.n 16 (.s 16 28) (.s 16 22) (.n 8 (.n 36 (.s 8 28) (.n 20 (.s 8 20) (.s 20 20) (.n 58 (.n
  50 (.s 8 50) (.n 4 (.s 4 4) (.s 4 36) (.n 72 (.s 28 44) (.s 22 50) (.g 16 20 4))) (.g 16 16 2))
  (.s 22 36) (.g 20 20 2))) (.g 2 16 2)) (.n 14 (.s 14 14) (.s 8 14) (.n 30 (.n 46 (.n 48 (.n 60
  (.s 30 30) (.s 22 38) (.n 80 (.n 34 (.s 34 46) (.n 6 (.n 42 (.s 6 42) (.s 8 34) (.g 2 42 2)) (.s
  6 34) (.g 2 6 6)) (.g 2 14 2)) (.s 40 40) (.g 2 60 2))) (.s 8 40) (.g 14 16 2)) (.s 8 38) (.g 14
  14 2)) (.s 8 22) (.g 14 30 2))) (.n 76 (.n 88 (.s 44 44) (.n 50 (.n 6 (.s 6 44) (.n 34 (.n 42
  (.s 34 42) (.n 48 (.s 28 48) (.s 6 42) (.n 19 (.n 68 (.s 34 34) (.n 31 (.s 19 31) (.n 74 (.n 37
  (.s 37 37) (.s 6 31) (.g 8 11 2)) (.s 6 68) (.g 8 48 2)) (.g 2 11 2)) (.g 2 48 2)) (.s 19 19)
  (.g 11 19 2))) (.g 2 42 2)) (.s 6 34) (.g 8 8 2)) (.g 2 6 6)) (.s 38 50) (.g 16 16 2)) (.g 8 62
  2)) (.s 38 38) (.g 2 2 8)))) (.n 6 (.n 12 (.s 6 6) (.s 12 28) (.n 50 (.s 6 44) (.s 22 28) (.n 16
  (.n 20 (.n 32 (.s 16 16) (.n 4 (.s 4 16) (.s 4 28) (.g 2 12 4)) (.g 2 12 2)) (.s 20 20) (.g 12
  20 2)) (.s 16 22) (.g 16 16 2)))) (.s 6 22) (.g 2 6 6)) (.n 16 (.n 8 (.s 8 8) (.n 48 (.n 60 (.s
  16 44) (.s 22 38) (.n 14 (.n 32 (.s 16 16) (.s 8 32) (.n 7 (.s 7 7) (.n 1 (.n 4 (.s 4 44) (.s 4
  4) (.n 15 (.s 1 14) (.s 7 8) (.g 11 15 4))) (.s 1 7) (.g 1 1 1)) (.g 7 7 2))) (.s 8 14) (.g 14
  28 2))) (.s 8 40) (.g 2 28 2)) (.g 2 8 2)) (.s 16 22) (.g 16 28 2))

def tree11_93_96 : Tree :=
  .n 40 (.n 4 (.s 4 40) tree11_93_92 (.n 42 tree11_93_93 (.n 20 (.s 20 20) (.s 20 22) (.n 84 (.s
  40 44) (.s 42 42) (.n 64 (.n 24 (.s 24 40) (.n 46 (.n 18 (.s 18 46) (.s 18 24) (.n 48 (.n 8 (.s
  8 40) (.n 30 (.n 16 (.s 16 30) (.s 8 8) (.n 32 (.s 32 32) (.s 8 24) (.g 16 32 4))) (.s 8 22) (.g
  18 30 4)) (.g 4 8 8)) (.s 24 24) (.g 18 48 2))) (.s 22 24) (.g 20 46 2)) (.g 2 4 2)) (.s 22 42)
  (.g 2 64 2)))) (.g 2 4 4))) (.n 62 (.n 31 (.s 31 31) (.n 18 (.s 18 44) (.s 18 22) tree11_93_94)
  (.g 2 11 2)) (.s 22 40) (.n 38 (.n 6 (.s 6 38) (.n 82 (.s 38 44) (.n 42 (.n 76 (.s 38 38) (.s 6
  76) (.n 88 (.s 44 44) (.s 6 82) (.n 80 (.s 38 42) (.s 40 40) (.n 60 (.n 16 (.s 16 44) (.s 6 16)
  (.n 28 (.n 46 (.n 56 (.s 28 28) (.n 8 (.s 8 38) (.n 18 (.s 18 28) (.s 18 22) (.n 26 (.n 4 (.s 4
  38) (.s 4 4) (.n 20 (.s 20 26) (.s 20 20) (.g 20 20 4))) (.s 26 56) (.g 18 26 2))) (.g 8 62 2))
  (.g 2 56 2)) (.s 6 40) (.g 16 46 2)) (.s 6 22) (.g 16 28 2))) (.s 22 60) (.g 2 60 2))))) (.s 40
  42) (.g 2 42 2)) (.g 2 62 2)) (.g 2 6 6)) tree11_93_95 (.n 18 (.n 9 (.s 9 9) (.n 31 (.n 49 (.s
  18 31) (.s 9 40) (.n 20 (.n 10 (.s 10 10) (.n 1 (.n 5 (.n 4 (.s 1 4) (.n 6 (.s 1 5) (.s 4 6) (.g
  6 38 2)) (.g 2 11 4)) (.s 5 5) (.g 2 2 5)) (.s 1 9) (.g 1 1 1)) (.g 10 10 2)) (.s 20 20) (.g 11
  20 2))) (.s 9 22) (.g 2 11 2)) (.g 9 11 2)) (.s 18 22) (.g 2 18 2)))) (.g 11 11 2)

def tree11_93_97 : Tree :=
  .n 32 (.n 64 (.s 32 32) (.n 16 (.s 16 16) (.s 8 8) (.n 36 (.s 4 32) (.n 28 (.s 4 28) (.s 8 28)
  (.n 5 (.n 10 (.s 5 5) (.n 74 (.n 42 (.s 32 42) (.s 22 42) (.n 12 (.n 24 (.s 12 12) (.n 62 (.s 12
  62) (.n 48 (.n 70 (.s 4 70) (.s 8 62) (.n 26 (.s 26 48) (.s 10 26) (.g 26 26 2))) (.s 24 24) (.g
  2 28 2)) (.g 2 42 2)) (.g 2 24 2)) (.s 10 12) (.g 12 12 2))) (.s 10 64) (.g 28 28 2)) (.g 10 16
  2)) (.n 10 (.n 13 (.n 14 (.s 4 10) (.s 8 14) (.n 3 (.s 3 10) (.s 3 5) (.g 3 14 3))) (.s 5 8) (.g
  13 13 2)) (.s 5 5) (.g 10 16 2)) (.g 5 5 2))) (.g 2 16 2))) (.g 2 44 2)) (.n 24 (.n 64 (.n 40
  (.s 24 40) (.s 8 32) (.n 20 (.s 4 20) (.n 12 (.s 12 12) (.s 8 12) (.n 10 (.n 14 (.s 4 10) (.s 8
  14) (.g 12 14 2)) (.s 10 10) (.g 10 12 2))) (.g 2 20 2))) (.s 32 32) (.g 2 44 2)) (.s 8 24) (.g
  2 24 2)) (.n 6 (.n 12 (.s 6 6) (.n 24 (.n 10 (.s 4 6) (.s 10 12) (.n 30 (.s 6 24) (.s 8 22) (.g
  2 10 2))) (.s 12 12) (.g 2 24 2)) (.g 2 12 2)) (.n 3 (.n 7 (.s 3 4) (.n 13 (.n 16 (.s 3 13) (.s
  6 16) (.n 10 (.s 3 10) (.n 1 (.s 1 3) (.s 1 6) (.n 5 (.n 20 (.n 25 (.s 5 20) (.n 33 (.s 13 20)
  (.s 8 25) (.g 2 33 1)) (.g 1 25 2)) (.s 10 10) (.g 1 1 2)) (.s 5 5) (.g 2 5 1))) (.g 10 16 2)))
  (.s 6 7) (.g 13 13 2)) (.g 7 7 2)) (.s 3 3) (.g 2 3 3)) (.n 30 (.n 26 (.s 4 26) (.n 52 (.n 56
  (.s 4 52) (.n 82 (.s 30 52) (.s 26 56) (.g 32 32 2)) (.g 6 32 2)) (.s 26 26) (.g 2 32 2)) (.g 2
  6 2)) (.s 8 22) (.g 6 6 2)))

def tree11_93_98 : Tree :=
  .n 9 (.n 13 (.s 4 9) (.n 18 (.s 9 9) (.n 5 (.s 4 5) (.s 5 13) (.n 31 (.n 35 (.s 4 31) (.s 13 22)
  (.n 40 (.s 9 31) (.s 18 22) (.n 11 (.n 15 (.s 4 11) (.n 3 (.n 28 (.s 3 28) (.s 13 15) (.g 2 8
  2)) (.s 3 15) (.g 3 5 3)) (.g 2 15 2)) (.s 11 11) (.g 11 11 2)))) (.s 13 18) (.g 5 8 2))) (.g 8
  18 2)) (.g 13 13 2)) (.n 13 (.n 18 (.n 31 (.s 13 18) (.s 9 22) (.n 11 (.n 5 (.s 5 13) (.n 24 (.s
  11 13) (.n 14 (.s 4 14) (.s 5 9) (.n 12 (.n 46 (.n 1 (.s 1 11) (.n 64 (.s 18 46) (.n 40 (.n 63
  (.n 51 (.s 11 40) (.n 17 (.s 4 13) (.s 5 17) (.n 52 (.s 11 52) (.s 1 51) (.g 17 17 2))) (.g 2 31
  2)) (.s 1 63) (.g 14 31 2)) (.s 24 40) (.g 8 14 2)) (.g 2 44 2)) (.g 8 14 1)) (.s 22 24) (.g 14
  14 2)) (.s 12 12) (.g 12 14 2))) (.g 2 24 2)) (.g 5 8 2)) (.s 11 11) (.g 2 11 2))) (.s 9 9) (.g
  8 18 2)) (.s 9 13) (.g 13 13 2)) (.n 35 (.n 70 (.s 35 35) (.n 92 (.n 88 (.s 4 88) (.n 18 (.n 17
  (.s 17 18) (.n 36 (.s 18 18) (.n 71 (.n 39 (.s 4 35) (.s 17 22) (.n 19 (.n 90 (.s 19 71) (.n 53
  (.s 18 35) (.s 17 36) (.n 73 (.s 19 73) (.s 17 73) (.g 2 53 2))) (.g 9 9 8)) (.s 17 19) (.g 2 19
  2))) (.s 17 71) (.g 9 44 2)) (.g 9 9 2)) (.g 9 17 2)) (.s 18 70) (.g 8 18 2)) (.g 8 8 8)) (.s 22
  70) (.g 2 9 9)) (.g 8 44 2)) (.n 13 (.n 70 (.n 17 (.s 4 13) (.n 83 (.s 13 70) (.n 18 (.n 34 (.n
  36 (.s 18 18) (.n 57 (.s 13 57) (.s 22 35) (.n 30 (.s 4 30) (.n 31 (.s 13 18) (.n 66 (.s 4 66)
  (.s 17 66) (.n 6 (.n 3 (.s 3 3) (.n 28 (.s 6 28) (.s 3 28) (.g 2 8 2)) (.g 8 9 3)) (.s 6 30) (.g
  6 6 6))) (.g 8 31 2)) (.g 9 30 2))) (.g 9 9 2)) (.s 17 17) (.g 8 8 2)) (.s 17 18) (.g 8 18 2))
  (.g 2 9 8)) (.g 9 17 2)) (.s 35 35) (.g 8 44 2)) (.s 13 22) (.g 13 13 2)) (.g 8 9 2))

def tree11_93_99 : Tree :=
  .n 32 (.n 24 (.s 8 24) (.n 64 (.s 32 32) (.n 40 (.s 8 32) (.s 24 40) (.n 20 (.n 12 (.s 8 12) (.s
  12 12) (.n 42 (.n 10 (.s 10 10) (.n 74 (.s 32 42) (.s 10 64) (.g 12 44 2)) (.g 10 12 2)) (.s 22
  42) (.g 12 12 2))) (.s 4 20) (.g 2 20 2))) (.g 2 44 2)) (.g 2 24 2)) (.n 64 (.n 16 (.s 8 8) (.s
  16 16) (.n 10 (.n 18 (.s 8 10) (.s 4 18) (.n 54 (.s 10 54) (.s 22 32) (.g 18 18 2))) (.s 10 22)
  (.g 10 16 2))) (.s 32 32) (.g 2 44 2)) (.n 1 (.n 7 (.s 1 7) (.n 3 (.n 11 (.s 3 8) (.s 4 7) (.n
  15 (.n 12 (.s 3 12) (.n 24 (.n 14 (.s 1 14) (.s 7 7) (.n 34 (.n 31 (.s 3 31) (.n 43 (.n 40 (.s 3
  40) (.n 52 (.n 76 (.s 24 52) (.n 64 (.n 61 (.s 3 61) (.n 18 (.s 3 15) (.s 4 18) (.n 68 (.s 34
  34) (.s 7 61) (.g 18 32 2))) (.g 11 32 2)) (.s 12 64) (.g 2 44 2)) (.g 14 44 2)) (.s 12 40) (.g
  2 32 2)) (.g 11 11 2)) (.s 12 31) (.g 11 14 2)) (.g 2 11 2)) (.s 12 22) (.g 2 14 2))) (.s 12 12)
  (.g 2 24 2)) (.g 2 12 2)) (.s 7 15) (.g 11 15 2))) (.s 3 4) (.g 2 3 3)) (.g 7 7 2)) (.n 3 (.n 5
  (.s 3 5) (.s 1 4) (.n 21 (.n 13 (.s 8 13) (.n 9 (.n 12 (.s 3 9) (.s 1 12) (.g 2 12 2)) (.s 4 9)
  (.g 5 9 2)) (.g 13 13 2)) (.s 1 21) (.g 5 21 2))) (.s 1 3) (.g 2 3 3)) (.n 11 (.n 3 (.s 3 8) (.n
  25 (.n 33 (.s 8 25) (.n 55 (.n 19 (.s 8 11) (.s 3 19) (.n 30 (.s 25 30) (.s 3 30) (.g 2 19 1)))
  (.s 22 33) (.g 2 44 1)) (.g 2 33 1)) (.s 3 22) (.g 1 25 2)) (.g 3 32 1)) (.s 11 11) (.g 1 1 1)))

def tree11_93_100 : Tree :=
  .n 22 (.n 44 (.s 22 22) (.n 11 (.s 11 11) tree11_93_75 tree11_93_81) (.n 4 (.n 8 (.s 4 4)
  tree11_93_82 (.n 18 (.s 4 18) (.n 6 (.n 28 (.s 6 22) (.n 10 (.s 4 6) (.s 10 18) (.n 36 (.n 16
  (.s 6 16) (.n 72 (.s 36 36) (.n 88 (.n 82 (.s 6 82) (.n 64 (.n 24 (.s 24 64) (.n 14 (.s 14 22)
  (.s 14 14) (.n 12 (.s 6 6) (.s 12 12) (.g 12 14 2))) (.g 2 24 2)) (.s 18 64) (.g 2 44 2)) (.g 2
  8 8)) (.s 16 72) (.g 8 8 8)) (.g 10 44 2)) (.g 10 16 2)) (.s 18 18) (.g 8 10 2))) (.g 2 8 2))
  (.n 24 (.n 28 (.s 4 24) (.n 34 (.n 12 (.s 12 12) (.s 6 6) (.n 38 (.s 4 34) (.n 32 (.n 64 (.s 32
  32) (.n 70 (.n 92 (.s 22 70) (.s 28 64) (.g 8 12 8)) (.s 6 64) (.g 8 44 2)) (.g 2 44 2)) (.s 6
  32) (.g 2 12 2)) (.g 8 12 2))) (.s 6 28) (.g 8 8 2)) (.g 2 8 2)) (.s 6 18) (.g 2 24 2)) (.n 26
  (.s 4 22) (.n 13 (.n 9 (.s 4 9) (.s 9 9) (.n 17 (.s 4 13) (.n 35 (.s 13 22) (.s 17 18) (.g 8 9
  2)) (.g 9 17 2))) (.s 13 13) (.g 13 13 2)) (.g 2 6 2))) (.g 8 18 2))) (.n 8 tree11_93_83 (.s 4
  4) tree11_93_84) (.g 4 4 4))) (.n 44 (.n 11 tree11_93_90 (.s 11 11) tree11_93_96) (.s 22 22) (.n
  4 (.n 8 (.s 4 4) tree11_93_97 tree11_93_98) (.n 8 tree11_93_99 (.s 4 4) (.n 18 (.n 6 (.n 24 (.s
  6 18) (.n 28 (.n 34 (.s 6 28) (.n 12 (.s 6 6) (.s 12 12) (.n 38 (.n 32 (.s 6 32) (.n 64 (.n 70
  (.s 6 64) (.n 92 (.s 28 64) (.s 22 70) (.g 8 12 8)) (.g 8 44 2)) (.s 32 32) (.g 2 44 2)) (.g 2
  12 2)) (.s 4 34) (.g 8 12 2))) (.g 8 8 2)) (.s 4 24) (.g 2 8 2)) (.g 2 24 2)) (.n 28 (.n 10 (.s
  10 18) (.s 4 6) (.n 16 (.n 36 (.s 18 18) (.n 34 (.s 16 18) (.n 72 (.n 38 (.n 88 (.s 16 72) (.n
  76 (.s 38 38) (.n 82 (.n 64 (.s 18 64) (.n 24 (.n 12 (.s 12 12) (.s 6 6) (.n 14 (.s 14 14) (.s
  14 22) (.g 12 14 2))) (.s 24 64) (.g 2 24 2)) (.g 2 44 2)) (.s 6 76) (.g 2 8 8)) (.g 2 2 8)) (.g
  8 8 8)) (.s 4 34) (.g 10 10 2)) (.s 36 36) (.g 10 44 2)) (.g 8 8 2)) (.g 8 10 2)) (.s 6 16) (.g
  10 16 2))) (.s 6 22) (.g 2 8 2)) (.n 26 (.n 13 (.s 13 13) (.n 9 (.s 9 9) (.s 4 9) (.n 17 (.n 35
  (.s 17 18) (.s 13 22) (.g 8 9 2)) (.s 4 13) (.g 9 17 2))) (.g 13 13 2)) (.s 4 22) (.g 2 6 2)))
  (.s 4 18) (.g 8 18 2))) (.g 4 4 4))) (.g 2 2 2)

def tree11_93 : Tree :=
  (.n 2 (.n 4 (.s 2 2) (.n 8 tree11_93_12 (.s 4 4) (.n 1 (.s 1 1) tree11_93_15 (.n 18 tree11_93_16
  tree11_93_17 (.g 1 8 1)))) (.n 44 tree11_93_24 (.n 1 (.s 1 1) (.n 43 (.n 45 (.s 2 43) (.s 1 44)
  (.n 41 (.s 2 41) (.n 85 (.n 42 (.s 42 43) (.s 1 41) (.n 3 (.n 82 (.s 3 82) (.s 41 41) (.g 4 42
  4)) (.s 3 41) (.g 3 3 4))) (.s 41 44) (.g 4 45 4)) (.n 86 (.s 43 43) (.n 85 (.n 42 (.s 42 43)
  (.s 42 44) (.n 87 (.s 2 85) (.s 1 86) tree11_93_25)) (.s 1 85) (.g 4 45 4)) tree11_93_26))) (.s
  1 43) (.n 22 tree11_93_31 (.s 22 22) tree11_93_33)) tree11_93_34) (.g 4 4 4))) tree11_93_69
  tree11_93_100)

lemma none10 : ¬ ∃ c, restricted 10 86 c := tree10_86.excludes (by decide +kernel)
lemma none11 : ¬ ∃ c, restricted 11 94 c := tree11_94.excludes (by decide +kernel)
lemma none12 : ¬ ∃ c, restricted 12 104 c := tree12_104.excludes (by decide +kernel)
lemma full10 (c : Colouring 85) : restricted 10 85 c → full 10 85 c :=
  tree10_85.upgrades (by decide +kernel) c
lemma full11 (c : Colouring 93) : restricted 11 93 c → full 11 93 c :=
  tree11_93.upgrades (by decide +kernel) c

lemma finite_exclusions (k : ℕ) (h : k = 10 ∨ k = 11 ∨ k = 12) :
    (¬ ∃ c, restricted k (S k) c) ∧ (agree k (S k) ↔ k = 10 ∨ k = 11) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨none10, iff_of_true
      (Set.ext fun c => ⟨weaken (by decide), full10 c⟩) (by decide)⟩
  · exact ⟨none11, iff_of_true
      (Set.ext fun c => ⟨weaken (by decide), full11 c⟩) (by decide)⟩
  · refine ⟨none12, iff_of_false (fun ha => ?_) (by decide)⟩
    obtain ⟨c, hr, hf⟩ := bad12
    exact hf ((Set.ext_iff.mp ha c).mpr hr)

lemma finite_witnesses (k : ℕ) (h : eligible k) (lo : 13 ≤ k) (hi : k < 30) :
    ∃ c, restricted k (S k) c := by
  simp [eligible] at h
  have cases : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, word13⟩
  · exact ⟨_, word14⟩
  · exact ⟨_, word15⟩
  · exact ⟨_, word16⟩
  · exact ⟨_, word21⟩
  · exact ⟨_, word22⟩
  · exact ⟨_, word23⟩
  · exact ⟨_, word24⟩
  · exact ⟨_, word25⟩
  · exact ⟨_, word26⟩
  · exact ⟨_, word27⟩

lemma residue_add (a m x y : ℕ) (hm : 0 < m) :
    let r := fun i => a*i % m
    r (x+y) = r x + r y ∨ r (x+y) + m = r x + r y := by
  dsimp
  rw [Nat.mul_add, Nat.add_mod]
  have hx := Nat.mod_lt (a*x) hm
  have hy := Nat.mod_lt (a*y) hm
  by_cases h : a*x%m + a*y%m < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma large (k : ℕ) (hk : 30 ≤ k) (n : ℕ) (hn : n < 10 * (k - 2)) :
    ∃ c, restricted k n c := by

  let h := k-2
  let m := 10*h
  have hh : 28 ≤ h := by unfold h; omega
  have hm : 0 < m := by unfold m; omega
  let a := if (2*h+1)%5 = 0 then 2*h-1 else 2*h+1
  have ha : a = 2*h-1 ∨ a = 2*h+1 := by unfold a; split <;> simp
  have odd : a%2 = 1 := by omega
  have cop : Nat.Coprime m a := by
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · unfold Nat.Coprime
      rw [Nat.gcd_rec 10]
      have cases : a%10 = 1 ∨ a%10 = 3 ∨ a%10 = 7 ∨ a%10 = 9 := by
        unfold a; split <;> omega
      rcases cases with e|e|e|e <;> rw [e] <;> decide
    · let d := h.gcd a
      have dh : d ∣ 2*h := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h a) _
      have da : d ∣ a := Nat.gcd_dvd_right h a
      apply Nat.dvd_one.mp
      change d ∣ 1
      rcases ha with e|e
      · convert Nat.dvd_sub dh da using 1
        omega
      · convert Nat.dvd_sub da dh using 1
        omega
  let r := fun i => a*i%m
  have zero (i : ℕ) (hi : r i = 0) : m ∣ i :=
    cop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hi)
  let c : Colouring n := fun x =>
    if 6*r x.val < m ∨ 5*m < 6*r x.val ∨
      ((6*r x.val = m ∨ 6*r x.val = 5*m) ∧ 2*x.val < m) then .green
    else if 3*r x.val < m ∨ 2*m < 3*r x.val ∨ m ≤ 2*x.val ∧
      (3*r x.val = m ∨ 3*r x.val = 2*m) then .red else .blue
  have bounds (x : Point n) : 0 < x.val ∧ x.val < m ∧ r x.val < m :=
    ⟨x.property.1, lt_of_le_of_lt x.property.2 hn, Nat.mod_lt _ hm⟩
  have red (x : Point n) (hx : c x = .red) :
      ((m < 6*r x.val ∧ 3*r x.val < m) ∨ (2*m < 3*r x.val ∧ 6*r x.val < 5*m)) ∨
      (m ≤ 2*x.val ∧ (6*r x.val = m ∨ 3*r x.val = m ∨
        3*r x.val = 2*m ∨ 6*r x.val = 5*m)) := by
    unfold c at hx
    split at hx <;> first | contradiction | split at hx <;> first | contradiction | omega
  have blue (x : Point n) (hx : c x = .blue) :
      m ≤ 3*r x.val ∧ 3*r x.val ≤ 2*m ∧
      ((3*r x.val = m ∨ 3*r x.val = 2*m) → 2*x.val < m) := by
    unfold c at hx
    split at hx <;> first | contradiction | split at hx <;> first | contradiction | omega
  have green (x : Point n) (hx : c x = .green) :
      (6*r x.val ≤ m ∨ 5*m ≤ 6*r x.val) ∧
      ((6*r x.val = m ∨ 6*r x.val = 5*m) → 2*x.val < m) := by
    unfold c at hx
    split at hx
    · omega
    · split at hx <;> contradiction
  have add (x y t : ℕ) (e : x+y=t) :
      r t = r x + r y ∨ r t + m = r x + r y := e ▸ residue_add a m x y hm
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x y t hx hy ht e
    have X := red x hx
    have Y := red y hy
    have T := red t ht
    have := add _ _ _ e
    have bt := bounds t
    omega
  · intro x y t hx hy ht e
    have X := blue x hx
    have Y := blue y hy
    have T := blue t ht
    have A := add _ _ _ e
    have B := add _ _ _ (rfl : t.val+x.val = _)
    have lt : r (t.val+x.val) < m := Nat.mod_lt _ hm
    have Z := zero (t.val+x.val) (by omega)
    have bx := bounds x
    have bt := bounds t
    have le := Nat.le_of_dvd (show 0 < t.val+x.val by omega) Z
    omega
  · intro x y z t hx hy hz ht e
    change x.val+y.val+h*z.val=t.val at e
    have bz := bounds z
    have bt := bounds t
    have small : z.val < 10 := by
      by_contra! ge
      have := Nat.mul_le_mul_left h ge
      rw [Nat.mul_comm h 10] at this
      unfold m at bt
      omega
    have five : z.val = 5 := by
      have G := (green z hz).1
      change 6*(a*z.val%(10*h)) ≤ 10*h ∨ 5*(10*h) ≤ 6*(a*z.val%(10*h)) at G
      have cases : z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 ∨
          z.val = 6 ∨ z.val = 7 ∨ z.val = 8 ∨ z.val = 9 := by omega
      rcases cases with u|u|u|u|u|u|u|u|u <;> rw [u] at G ⊢
      all_goals first | rfl | rw [Nat.mod_eq_of_lt (by omega)] at G; omega |
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at G; omega
    rw [five] at e
    have half : r (h*5) = 5*h := by
      unfold r m
      conv => lhs; arg 1; arg 1; rw [← Nat.mod_add_div a 2, odd]
      have eq : 2*(a/2)*(h*5) = 10*h*(a/2) := by
        change 2*(a/2)*(h*5) = (2*5)*h*(a/2)
        ac_rfl
      rw [Nat.add_mul, Nat.one_mul, eq, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show h*5 < 10*h by omega)]
      omega
    have X := green x hx
    have Y := green y hy
    have T := green t ht
    have A := add _ _ _ e
    have B := add _ _ _ (rfl : x.val+y.val = _)
    have C := add _ _ _ (rfl : x.val+t.val = _)
    have lx : r (x.val+y.val) < m := Nat.mod_lt _ hm
    have lc : r (x.val+t.val) < m := Nat.mod_lt _ hm
    have bx := bounds x
    have by' := bounds y
    have M : m = 10*h := rfl
    have Z := zero (x.val+t.val) (by omega)
    have le := Nat.le_of_dvd (show 0 < x.val+t.val by omega) Z
    omega

/-- Given the known full threshold, classify both questions. The final
bound applies to every residue and asserts feasibility below 10(k-2). -/
theorem main_theorem :
    (∀ k, eligible k → threshold (full k) (S k) →
      (threshold (restricted k) (S k) ↔ k = 10 ∨ k = 11 ∨ k = 12) ∧
      (threshold (restricted k) (S k) → (agree k (S k) ↔ k = 10 ∨ k = 11))) ∧
    (∀ k : ℕ, 30 ≤ k → ∀ n < 10 * (k - 2), ∃ c, restricted k n c) := by
  refine ⟨?_, large⟩
  intro k hk hf
  have lower : 10 ≤ k := by
    have h := hk
    simp [eligible] at h
    omega
  have necessary (hr : threshold (restricted k) (S k)) :
      k = 10 ∨ k = 11 ∨ k = 12 := by
    by_contra h
    apply hr.1.2
    by_cases hi : k < 30
    · exact finite_witnesses k hk (by omega) hi
    · exact large k (by omega) _ (by unfold S; split <;> omega)
  exact ⟨⟨necessary, fun h => transfer (by omega) hf (finite_exclusions k h).1⟩,
    fun hr => (finite_exclusions k (necessary hr)).2⟩

lemma atBound {k n : ℕ} {c : Colouring n} (hc : restricted k n c)
    (hu : ¬ ∃ d, restricted k (n+1) d) : threshold (restricted k) (n+1) := by
  refine ⟨⟨by omega, hu⟩, ?_⟩
  intro m hm
  by_contra! h
  let f : Point m → Point n := fun x =>
    ⟨x.val, x.property.1, Nat.le_trans x.property.2 (by omega)⟩
  exact hm.2 ⟨c ∘ f, fun x y t => hc.1 (f x) (f y) (f t),
    fun x y t => hc.2.1 (f x) (f y) (f t),
    fun x y z t => hc.2.2 (f x) (f y) (f z) (f t)⟩

lemma case10 : S 10 = 86 ∧ threshold (restricted 10) 86 ∧ agree 10 86 := by
  have h := finite_exclusions 10 (by decide)
  exact ⟨rfl, atBound word10 h.1, h.2.mpr (by decide)⟩

lemma hypotheses_realised : ∃ k, eligible k ∧ threshold (full k) (S k) := by
  refine ⟨10, by simp [eligible], ?_⟩
  rw [case10.1]
  refine ⟨⟨by decide, fun ⟨c, hc⟩ => case10.2.1.1.2 ⟨c, weaken (by decide) hc⟩⟩, ?_⟩
  intro n hn
  by_contra! h
  have ex : ∃ c, restricted 10 (86 - 1) c := by
    by_contra he
    have := case10.2.1.2 (show 0 < 86 - 1 ∧ ¬ ∃ c, restricted 10 (86 - 1) c from
      ⟨by decide, he⟩)
    omega
  obtain ⟨c, hc⟩ := ex
  have hf : full 10 (86 - 1) c := (Set.ext_iff.mp case10.2.2 c).mpr hc
  let f : Point n → Point (86 - 1) := fun x =>
    ⟨x.val, x.property.1, Nat.le_trans x.property.2 (by omega)⟩
  apply hn.2
  exact ⟨c ∘ f, fun x y t => hf.1 (f x) (f y) (f t),
    fun x y t => hf.2.1 (f x) (f y) (f t),
    fun x t => hf.2.2 (f ∘ x) (f t)⟩

lemma case11 : S 11 = 94 ∧ threshold (restricted 11) 94 ∧ agree 11 94 := by
  have h := finite_exclusions 11 (by decide)
  exact ⟨rfl, atBound word11 h.1, h.2.mpr (by decide)⟩

lemma case12 : S 12 = 104 ∧ threshold (restricted 12) 104 ∧
    ∃ c, restricted 12 103 c ∧ ¬ full 12 103 c := by
  exact ⟨rfl, atBound word12 (finite_exclusions 12 (by decide)).1, bad12⟩

lemma case13 : S 13 = 113 ∧ ∃ c, restricted 13 113 c ∧ ¬ full 13 113 c := ⟨rfl, bad13⟩

end P073
