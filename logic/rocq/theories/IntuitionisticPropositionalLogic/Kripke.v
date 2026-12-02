(** * Kripke: relational models as Heyting algebras

    Truth tables explain classical logic. _Kripke models_ (Kripke 1965)
    play the same role for intuitionistic logic, and the intuition is
    short:

    - a _world_ is a state of knowledge;
    - [w ⊑ w'] says that [w'] is a possible future of [w], in which we know
      at least as much;
    - [w ⊩ A], "[w] forces [A]", says that [A] is established at [w].
      Once established, it stays established: forcing is _persistent_.

    Conjunction and disjunction are checked at the current world. An
    implication [A ⟶ B] is forced at [w] when _every future_ that
    establishes [A] also establishes [B]. Negation [¬A] says that [A] will
    never be established. So [A ∨ ¬A] fails at a world where [A] is not
    known yet but could still become known.

    This file shows that Kripke models are not a new kind of semantics
    but a particular family of Heyting algebras. The up-closed sets of
    worlds form a Heyting algebra, and forcing is membership in
    [⟦A⟧]. Soundness for Kripke models is then a corollary of [Semantics.v].
    Small Kripke models then refute excluded middle and its relatives. *)

From IntuitionisticPropositionalLogic Require Export Semantics.

Local Open Scope ipl_scope.
Local Open Scope type_scope.

(** ** Frames and models

    A _frame_ is a type of worlds with a preorder. We reuse stdpp's [⊑]
    for the order on worlds. *)
Record frame : Type := {
  world :> Type;
  world_le : SqSubsetEq world;
  world_preorder : PreOrder world_le;
}.

#[export] Existing Instance world_le.
#[export] Instance world_preorder' (F : frame) : PreOrder (⊑@{F}) :=
  world_preorder F.

(** A _model_ adds a valuation that says which variables are known at
    which worlds. Knowledge is never lost, so the valuation must be
    monotone. *)
Record model : Type := {
  frame_of :> frame;
  val : nat -> frame_of -> Prop;
  val_mono p (w w' : frame_of) : w ⊑ w' -> val p w -> val p w';
}.

(** ** Forcing

    The textbook definition, clause by clause. We write [w ⊩[M] A] for
    "[w] forces [A] in the model [M]", and [w ⊮[M] A] for its negation. *)
Fixpoint forces (M : model) (w : M) (A : form) : Prop :=
  match A with
  | FVar p   => val M p w
  | FBot     => False
  | FTop     => True
  | FAnd A B => forces M w A ∧ forces M w B
  | FOr A B  => forces M w A ∨ forces M w B
  | FImp A B => ∀ w' : M, w ⊑ w' -> forces M w' A -> forces M w' B
  end.

Notation "w ⊩[ M ] A" := (forces M w A)
  (at level 92, M at level 200, no associativity, format "w  ⊩[ M ]  A") : ipl_scope.
Notation "w ⊮[ M ] A" := (not (forces M w A))
  (at level 92, M at level 200, no associativity, format "w  ⊮[ M ]  A") : ipl_scope.

(** A sequent is _Kripke-valid_ when every world that forces the
    hypothesis forces the conclusion, in every model. *)
Definition kvalid (A B : form) : Prop :=
  ∀ (M : model) (w : M), w ⊩[M] A -> w ⊩[M] B.

Notation "A ⊨ₖ B" := (kvalid A B) (at level 92, no associativity) : ipl_scope.

(** ** Up-sets form a Heyting algebra

    A set of worlds is _up-closed_ when it is closed under going to the
    future. Up-sets are the possible meanings of a formula: the worlds
    where it is forced. *)
Record upset (F : frame) : Type := {
  up_mem : F -> Prop;
  up_closed w w' : w ⊑ w' -> up_mem w -> up_mem w';
}.
Arguments up_mem {F} _ _.
Arguments up_closed {F} _ _ _ _ _.

#[export] Instance upset_elem_of (F : frame) : ElemOf F (upset F) :=
  λ w X, up_mem X w.

(** The operations. [⊓] and [⊔] are intersection and union, which
    preserve up-closure. The interesting one is [⇨]. The pointwise
    implication [{w | w ∈ X → w ∈ Y}] is not up-closed in general: on
    [w0 ⊑ w1] take [X = {w1}] and [Y = ∅]; the implication holds at [w0]
    and fails at [w1]. So [X ⇨ Y] collects the worlds _all of whose
    futures_ in [X] lie in [Y]. This is the Kripke clause for [⟶]. *)
Definition up_top (F : frame) : upset F :=
  {| up_mem _ := True; up_closed _ _ _ H := H |}.

Definition up_bot (F : frame) : upset F :=
  {| up_mem _ := False; up_closed _ _ _ H := H |}.

Definition up_meet {F : frame} (X Y : upset F) : upset F :=
  {| up_mem w := w ∈ X ∧ w ∈ Y;
     up_closed w w' Hw H :=
       conj (up_closed X w w' Hw (proj1 H)) (up_closed Y w w' Hw (proj2 H)) |}.

Definition up_join {F : frame} (X Y : upset F) : upset F :=
  {| up_mem w := w ∈ X ∨ w ∈ Y;
     up_closed w w' Hw H :=
       match H with
       | or_introl H => or_introl (up_closed X w w' Hw H)
       | or_intror H => or_intror (up_closed Y w w' Hw H)
       end |}.

Definition up_impl {F : frame} (X Y : upset F) : upset F :=
  {| up_mem w := ∀ w', w ⊑ w' -> w' ∈ X -> w' ∈ Y;
     up_closed w w' Hw H u Hu := H u (transitivity Hw Hu) |}.

#[export] Instance upset_sqsubseteq F : SqSubsetEq (upset F) :=
  λ X Y, ∀ w, w ∈ X -> w ∈ Y.
#[export] Instance upset_top F : Top (upset F) := up_top F.
#[export] Instance upset_bottom F : Bottom (upset F) := up_bot F.
#[export] Instance upset_meet F : Meet (upset F) := up_meet.
#[export] Instance upset_join F : Join (upset F) := up_join.
#[export] Instance upset_himpl F : HImpl (upset F) := up_impl.

Ltac up_unfold :=
  unfold sqsubseteq, upset_sqsubseteq, top, upset_top, bottom, upset_bottom,
    meet, upset_meet, join, upset_join, himpl, upset_himpl, elem_of,
    upset_elem_of in *;
  cbn [up_mem up_top up_bot up_meet up_join up_impl] in *.

#[export] Instance upset_heyting (F : frame) : Heyting (upset F).
Proof.
  split; up_unfold.
  - split; [intros X w Hw; done | intros X Y Z HXY HYZ w Hw; auto].
  - done.
  - done.
  - naive_solver.
  - naive_solver.
  - (* z ⊓ x ⊑ y  ↔  z ⊑ x ⇨ y *)
    intros X Y Z. split.
    + intros H w Hw w' Hww' Hw'. apply H. split; [| done].
      by apply (up_closed Z w).
    + intros H w [Hz Hx]. by apply (H w Hz w).
Qed.

(** ** Forcing is membership

    The valuation of a model is a family of up-sets, so [⟦A⟧] is defined
    in the up-set algebra. The forcing clauses compute exactly that
    up-set. *)
Definition model_val (M : model) (p : nat) : upset M :=
  {| up_mem := val M p; up_closed := val_mono M p |}.

Lemma forces_interp (M : model) (w : M) A :
  w ⊩[M] A ↔ w ∈ ⟦A⟧(model_val M).
Proof.
  induction A as [p | | | A IHA B IHB | A IHA B IHB | A IHA B IHB] in w |- *;
    cbn [forces interp]; up_unfold; [done .. | | |].
  - by rewrite IHA, IHB.
  - by rewrite IHA, IHB.
  - split; intros H w' Hw; specialize (H w' Hw); by rewrite IHA, IHB in *.
Qed.

(** Persistence comes for free: [⟦A⟧] is an up-set. *)
Corollary forces_mono (M : model) (w w' : M) A :
  w ⊑ w' -> w ⊩[M] A -> w' ⊩[M] A.
Proof.
  rewrite !forces_interp. apply up_closed.
Qed.

(** So does soundness: Kripke models are Heyting algebras, and
    [Semantics.v] already proved soundness for all of them. *)
Theorem kripke_soundness A B : A ⊢ B -> A ⊨ₖ B.
Proof.
  intros D M w. rewrite !forces_interp.
  exact (soundness A B D (upset M) _ _ _ _ _ _ _ (model_val M) w).
Qed.

(** ** Countermodels

    Kripke soundness turns a single world that forces [A] but not [B]
    into a proof that [A ⊬ B]. Two small frames suffice for all the
    classical principles of [Formula.v].

    *** Two worlds in a row

<<
        w1     $0 known
        │
        w0     $0 not known yet
>>

    At [w0] the variable [$0] is not forced, but it might become known.
    So neither [$0] nor [¬$0] is forced at [w0]. *)
Inductive two := w0 | w1.

#[export] Instance two_le : SqSubsetEq two := λ u v, u = w0 ∨ v = w1.

Lemma two_preorder : PreOrder two_le.
Proof. split; [intros [] | intros [] [] []]; cbv; naive_solver. Qed.

Definition two_frame : frame := {| world_preorder := two_preorder |}.

Definition two_model : model :=
  {| frame_of := two_frame;
     val _ w := w = w1;
     val_mono _ u v Huv Hu := ltac:(destruct Huv; congruence) |}.


Lemma two_no_lem : w0 ⊮[two_model] $0 ∨ ¬$0.
Proof.
  cbn. intros [H | H]; [discriminate |].
  by apply (H w1); [right |].
Qed.

Theorem not_excluded_middle : ⊬ excluded_middle $0.
Proof.
  intros D. apply two_no_lem. exact (kripke_soundness _ _ D two_model w0 I).
Qed.

(** [¬¬$0] holds at [w0]: every future can see [w1], where [$0] is
    known. *)
Lemma two_no_dne : w0 ⊮[two_model] ¬¬$0 ⟶ $0.
Proof.
  cbn. intros H. assert (Hnn : ∀ u : two, w0 ⊑ u -> (∀ u' : two, u ⊑ u' -> u' = w1 -> False) -> False).
  { intros u _ Hn. by apply (Hn w1); [right |]. }
  discriminate (H w0 (or_introl eq_refl) Hnn).
Qed.

Theorem not_double_negation : ⊬ double_negation $0.
Proof.
  intros D. apply two_no_dne. exact (kripke_soundness _ _ D two_model w0 I).
Qed.

(** For Peirce's law take [B := ⊥]. No world forces [¬$0], so
    [¬$0 ⟶ $0] holds vacuously, while [$0] fails at [w0]. *)
Lemma two_no_peirce : w0 ⊮[two_model] peirce $0 ⊥.
Proof.
  cbn. intros H. discriminate (H w0 (or_introl eq_refl)
    (λ u _ Hn, False_rect _ (Hn w1 (or_intror eq_refl) eq_refl))).
Qed.

Theorem not_peirce : ⊬ peirce $0 ⊥.
Proof.
  intros D. apply two_no_peirce. exact (kripke_soundness _ _ D two_model w0 I).
Qed.

(** Contraposition cannot be reversed. With [A := ⊤] and [B := $0], the
    hypothesis [¬$0 ⟶ ¬⊤] holds vacuously because no world forces [¬$0],
    but [⊤ ⟶ $0] fails at [w0]. *)
Lemma two_no_contrapose_converse :
  (w0 ⊩[two_model] ¬$0 ⟶ ¬⊤) ∧ (w0 ⊮[two_model] ⊤ ⟶ $0).
Proof.
  cbn. split.
  - intros u _ Hn. exfalso. exact (Hn w1 (or_intror eq_refl) eq_refl).
  - intros H. discriminate (H w0 (or_introl eq_refl) I).
Qed.

Theorem not_contrapose_converse : ¬$0 ⟶ ¬⊤ ⊬ ⊤ ⟶ $0.
Proof.
  intros D. destruct two_no_contrapose_converse as [H1 H2].
  exact (H2 (kripke_soundness _ _ D two_model w0 H1)).
Qed.

(** *** The algebra behind the two-world model

    In classical set semantics the up-sets of [two_frame] are
    [∅ ⊂ {w1} ⊂ {w0, w1}], a three-element chain [0 < ½ < 1]. With [$0]
    at [½], [¬$0] is [0] and [$0 ∨ ¬$0] is [½ ≠ 1]. This three-element
    chain is the smallest Heyting algebra that is not Boolean.

    In Rocq the classification itself is not provable. An up-set is any
    up-closed predicate, so the constant predicate [λ _, P] is an up-set
    for every [P : Prop]. Placing it in the chain would decide [P]:
    empty gives [¬P], and either nonempty up-set gives [P] at [w1]. The
    three-element description holds for the _decidable_ up-sets. The
    lemma below needs none of this: it only uses the up-set of [$0]. *)
Lemma two_not_boolean : ¬ boolean (upset two_frame).
Proof.
  intros Hbool. apply two_no_lem. apply forces_interp.
  exact (Hbool (model_val two_model 0) w0 I).
Qed.

(** *** A fork

<<
      l     r       $0 known at l,  $1 known at r
       ╲   ╱
        root
>>

    At [root] the future can go two incompatible ways. That refutes
    principles that hold on every _linear_ frame, such as Dummett's
    [(A ⟶ B) ∨ (B ⟶ A)] and the weak excluded middle [¬A ∨ ¬¬A].
    Adding Dummett's axiom to IPL gives _Gödel–Dummett logic_, which is
    complete for linearly ordered frames.

    "Hold on every linear frame" is a statement of classical set
    semantics. With arbitrary [Prop]-valued atoms it fails constructively
    even on a one-world frame: with [$0 := P] and [$1 := ¬P], forcing
    [($0 ⟶ $1) ∨ ($1 ⟶ $0)] implies [¬P ∨ ¬¬P]. The fork below uses
    decidable atoms, so its countermodels need no such caveat. *)
Inductive fork := root | l | r.

#[export] Instance fork_le : SqSubsetEq fork := λ u v, u = root ∨ u = v.

Lemma fork_preorder : PreOrder fork_le.
Proof. split; [intros [] | intros [] [] []]; cbv; naive_solver. Qed.

Definition fork_frame : frame := {| world_preorder := fork_preorder |}.

Definition fork_val (p : nat) (w : fork) : Prop :=
  match p with 0 => w = l | _ => w = r end.

Definition fork_model : model :=
  {| frame_of := fork_frame;
     val := fork_val;
     val_mono p u v Huv Hu :=
       ltac:(destruct Huv as [-> | ->]; [destruct p; discriminate | done]) |}.

(** The leaves see only themselves. *)
Lemma fork_leaf_l (w : fork) : l ⊑ w -> w = l.
Proof. by intros [? | ?]. Qed.
Lemma fork_leaf_r (w : fork) : r ⊑ w -> w = r.
Proof. by intros [? | ?]. Qed.

Lemma fork_no_dummett : root ⊮[fork_model] dummett $0 $1.
Proof.
  cbn. intros [H | H].
  - discriminate (H l (or_introl eq_refl) eq_refl).
  - discriminate (H r (or_introl eq_refl) eq_refl).
Qed.

Theorem not_dummett : ⊬ dummett $0 $1.
Proof.
  intros D. apply fork_no_dummett. exact (kripke_soundness _ _ D fork_model root I).
Qed.

(** [¬$0] fails at [root] because of [l]. [¬¬$0] fails at [root]
    because [r] forces [¬$0]. *)
Lemma fork_no_weak_lem : root ⊮[fork_model] ¬$0 ∨ ¬¬$0.
Proof.
  cbn. intros [H | H].
  - exact (H l (or_introl eq_refl) eq_refl).
  - apply (H r (or_introl eq_refl)).
    intros w Hw Hl. apply fork_leaf_r in Hw. by subst.
Qed.

Theorem not_weak_excluded_middle : ⊬ ¬$0 ∨ ¬¬$0.
Proof.
  intros D. apply fork_no_weak_lem. exact (kripke_soundness _ _ D fork_model root I).
Qed.

(** The converse of [de_morgan_and] fails: no world forces [$0 ∧ $1],
    so [root] forces [¬($0 ∧ $1)], but it forces neither [¬$0] nor
    [¬$1]. *)
Lemma fork_no_de_morgan :
  (root ⊩[fork_model] ¬($0 ∧ $1)) ∧ (root ⊮[fork_model] ¬$0 ∨ ¬$1).
Proof.
  cbn. split.
  - intros w _ [-> ?]. discriminate.
  - intros [H | H].
    + exact (H l (or_introl eq_refl) eq_refl).
    + exact (H r (or_introl eq_refl) eq_refl).
Qed.

Theorem not_de_morgan_and : ¬($0 ∧ $1) ⊬ ¬$0 ∨ ¬$1.
Proof.
  intros D. destruct fork_no_de_morgan as [H1 H2].
  exact (H2 (kripke_soundness _ _ D fork_model root H1)).
Qed.
