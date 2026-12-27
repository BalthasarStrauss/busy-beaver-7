(* BEC7_Base.v — Axiom-free BusyCoq Inductive72 Binary-Counter (BEC / BEC_Pos) base for BB(7) *)
Require Export String NArith List.
From BusyCoq Require Export Individual72.
From BusyCoq Require Import Inductive.

Module Inductive72 := Inductive BB72.

Lemma step_rw_bec tm c1 c2:
  step tm c1 c2 <-> Inductive72.TM.step tm c1 c2.
Proof.
  split; intros H; destruct H; constructor; auto.
Qed.

Lemma progress_rw_bec tm c1 c2:
  progress tm c1 c2 <-> Inductive72.TM.progress tm c1 c2.
Proof.
  split; intro H.
  - induction H.
    + apply Inductive72.TM.progress_base. apply step_rw_bec; auto.
    + eapply Inductive72.TM.progress_step; [apply step_rw_bec; eauto | eauto].
  - induction H.
    + apply progress_base. apply step_rw_bec; auto.
    + eapply progress_step; [apply step_rw_bec; eauto | eauto].
Qed.

Lemma bec_carry_loop (tm : TM) (d1 d1p qL : list Sym) (QL : Q) :
  (forall l r, l <* d1 <{{QL}} qL *> r -[ tm ]->* l <{{QL}} qL *> d1p *> r) ->
  forall n l r, l <* d1 ^^ n <{{QL}} qL *> r -[ tm ]->* l <{{QL}} qL *> d1p ^^ n *> r.
Proof.
  intros Hc n. induction n; intros l r; cbn.
  - constructor.
  - simpl_tape. eapply evstep_trans. 1: apply Hc.
    eapply evstep_trans. 1: apply IHn. simpl_tape. constructor.
Qed.

Lemma bec_return_loop (tm : TM) (d0 d1p qR : list Sym) (QR : Q) :
  (forall l r, l <* qR {{QR}}> d1p *> r -[ tm ]->* l <* d0 <* qR {{QR}}> r) ->
  forall n l r, l <* qR {{QR}}> d1p ^^ n *> r -[ tm ]->* l <* d0 ^^ n <* qR {{QR}}> r.
Proof.
  intros Hr n. induction n; intros l r; cbn.
  - constructor.
  - simpl_tape. eapply evstep_trans. 1: apply Hr.
    eapply evstep_trans. 1: apply IHn. simpl_tape. constructor.
Qed.

Lemma prove_binary_inc_bridge_WF (tm : TM) (d1 d1p qL qR : list Sym) (QL QR0 QR : Q) :
  (forall l r, l <* d1 <{{QL}} r -[ tm ]->* l <{{QL}} d1p *> r) ->
  (forall l r, l <* (Inductive72.d1_to_d0 d1) <{{QL}} r -[ tm ]->+ l <* d1 {{QR0}}> r) ->
  (forall l r, l {{QR0}}> d1p *> r -[ tm ]->* l <* (Inductive72.d1_to_d0 d1) {{QR0}}> r) ->
  (forall l r, l {{QR0}}> qL *> r -[ tm ]->* l <* qR {{QR}}> r) ->
  Inductive72.ExtraRules_WF tm (Inductive72.side_binary_inc_rule d1 qL qR QL QR).
Proof.
  intros Hc Hi Hr Hb l r n.
  apply progress_rw_bec.
  eapply evstep_progress_trans.
  - apply (bec_carry_loop tm d1 d1p (@nil Sym) QL Hc n (l <* Inductive72.d1_to_d0 d1) (qL *> r)).
  - eapply progress_evstep_trans.
    + apply Hi.
    + eapply evstep_trans.
      * apply (bec_return_loop tm (Inductive72.d1_to_d0 d1) d1p (@nil Sym) QR0 Hr n (l <* d1) (qL *> r)).
      * apply Hb.
Qed.

Lemma prove_binary_Pos_inc_WF (tm : TM) (d0 d1 d1p d1a qL qR : list Sym) (QL QR : Q) :
  (forall l r, l <* d1 <{{QL}} qL *> r -[ tm ]->* l <{{QL}} qL *> d1p *> r) ->
  (forall l r, l <* d0 <{{QL}} qL *> r -[ tm ]->+ l <* d1 <* qR {{QR}}> r) ->
  (forall l r, l <* qR {{QR}}> d1p *> r -[ tm ]->* l <* d0 <* qR {{QR}}> r) ->
  (forall r, const 0 <* d1a <{{QL}} qL *> r -[ tm ]->+ const 0 <* d1a <* d0 <* qR {{QR}}> r) ->
  Inductive72.ExtraRules_WF tm (Inductive72.side_binary_Pos_inc_rule d0 d1 d1a qL qR QL QR).
Proof.
  intros Hc Hi Hr Ho. split.
  - intros l r n.
    apply progress_rw_bec.
    eapply evstep_progress_trans.
    + apply (bec_carry_loop tm d1 d1p qL QL Hc n (l <* d0) r).
    + eapply progress_evstep_trans.
      * apply Hi.
      * apply (bec_return_loop tm d0 d1p qR QR Hr n (l <* d1) r).
  - intros r n.
    apply progress_rw_bec.
    eapply evstep_progress_trans.
    + apply (bec_carry_loop tm d1 d1p qL QL Hc n (const 0 <* d1a) r).
    + eapply progress_evstep_trans.
      * apply Ho.
      * apply (bec_return_loop tm d0 d1p qR QR Hr n (const 0 <* d1a <* d0) r).
Qed.

Ltac check_mirror_id7_bec :=
  split;
  [intros q s Htr; destruct q, s; cbv in Htr |- *; congruence
  |intros q s w d q' Htr; destruct q, s; cbv in Htr |- *; inversion Htr; subst; reflexivity].

Lemma prove_bec7_mir : forall (tm tm_m : TM),
  Perm (flip tm) tm_m (fun q => q) ->
  ~ halts tm_m c0 ->
  ~ halts tm c0.
Proof.
  intros tm tm_m HP Hnh Hh.
  apply flip_halts in Hh.
  exact (perm_nonhalt _ _ _ A tape0 HP Hnh Hh).
Qed.

Lemma bec7_halts_bridge (tm : TM) :
  ~ Inductive72.TM.halts tm Inductive72.TM.c0 -> ~ halts tm c0.
Proof.
  intros Hnh Hh. apply Hnh.
  apply Inductive72.TM.halts_halts'. apply halts_halts' in Hh. exact Hh.
Qed.

Ltac solve_bec7_vm T0 bsz QL QR0 QR qL qR d1 d1p T :=
  apply bec7_halts_bridge;
  apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_BEC T0 bsz QL QR qL qR d1) T);
  [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor];
    eapply (prove_binary_inc_bridge_WF _ d1 d1p qL qR QL QR0 QR);
    intros; unfold Inductive72.d1_to_d0, s0; simpl_tape; es
  | vm_cast_no_check (eq_refl true) ].

Ltac solve_becpos7_vm T0 bsz QL QR qL qR d0 d1 d1p d1a T :=
  apply bec7_halts_bridge;
  apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_BEC_Pos T0 bsz QL QR qL qR d0 d1 d1a) T);
  [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor];
    eapply (prove_binary_Pos_inc_WF _ d0 d1 d1p d1a qL qR QL QR);
    intros; unfold s0; simpl_tape; es
  | vm_cast_no_check (eq_refl true) ].
