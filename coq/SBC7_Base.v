(* SBC7_Base.v — Axiom-free BusyCoq Inductive72 Skelet Binary-Counter Bell (SBC) base for BB(7) *)
From BusyCoq Require Export BEC7_Base.
Import ListNotations.

Lemma prove_sbc_inc_WF (tm : TM) (d0 d1 d1p d1a qL qR : list Sym) (QL QR : Q) :
  (forall l r, l <* d1 <{{QL}} qL *> r -[ tm ]->* l <{{QL}} qL *> d1p *> r) ->
  (forall l r, l <* d0 <{{QL}} qL *> r -[ tm ]->+ l <* d1 <* qR {{QR}}> r) ->
  (forall l r, l <* qR {{QR}}> d1p *> r -[ tm ]->* l <* d0 <* qR {{QR}}> r) ->
  Inductive72.ExtraRules_WF tm (Inductive72.side_binary_dec_inc_rule d0 d1 d1a qL qR QL QR).
Proof.
  intros Hc Hi Hr l r n. apply progress_rw_bec.
  eapply evstep_progress_trans.
  - apply (bec_carry_loop tm d1 d1p qL QL Hc n (l <* d0) r).
  - eapply progress_evstep_trans; [apply Hi | apply (bec_return_loop tm d0 d1p qR QR Hr n (l <* d1) r)].
Qed.

Lemma prove_sbc_ov1_WF (tm : TM) (d0 d1 d1p d1a pfx qLp qRp : list Sym) (QLp Qmid QRp : Q) :
  (forall l r, l <* d1 <{{QLp}} r -[ tm ]->* l <{{QLp}} d1p *> r) ->
  (forall r, const 0 <* d1a <{{QLp}} r -[ tm ]->+ const 0 <* d1a <* pfx {{Qmid}}> r) ->
  (forall l r, l <* pfx {{Qmid}}> d1p *> r -[ tm ]->* l <* d0 <* pfx {{Qmid}}> r) ->
  (forall l r, l <* pfx {{Qmid}}> qLp *> r -[ tm ]->* l <* d0 <* qRp {{QRp}}> r) ->
  Inductive72.ExtraRules_WF tm (Inductive72.side_binary_dec_ov1_rule d0 d1 d1a d1a qLp qRp QLp QRp).
Proof.
  intros Hc Ho Hr Hb r n. apply progress_rw_bec.
  eapply evstep_progress_trans.
  - apply (bec_carry_loop tm d1 d1p (@nil Sym) QLp Hc n (const 0 <* d1a) (qLp *> r)).
  - eapply progress_evstep_trans.
    + apply Ho.
    + eapply evstep_trans.
      * apply (bec_return_loop tm d0 d1p pfx Qmid Hr n (const 0 <* d1a) (qLp *> r)).
      * cbn. unfold s0. simpl_tape. apply Hb.
Qed.

Ltac solve_sbc7_vm T0 bsz QL QR Qmid qL qR qLp qRp d0 d1 d1p_r d1a pfx T :=
  apply bec7_halts_bridge;
  apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_SBC T0 bsz QL QR QL QR qL qR qLp qRp d0 d1 d1a) T);
  [ unfold Inductive72.Config_WF; cbn; constructor;
    [ eapply (prove_sbc_inc_WF _ d0 d1 d1p_r d1a qL qR QL QR); intros; unfold s0; simpl_tape; es
    | constructor;
      [ eapply (prove_sbc_ov1_WF _ d0 d1 d1p_r d1a pfx qLp qRp QL Qmid QR); intros; unfold s0; simpl_tape; es
      | constructor ] ]
  | vm_cast_no_check (eq_refl true) ].

Lemma prove_sbc_ov1_bridged_WF (tm : TM) (d0 d1 d1p d1a pfx qL sh qRp : list Sym) (QLp Qmid QRp : Q) :
  (forall l r, l <* d1 <{{QLp}} qL *> r -[ tm ]->* l <{{QLp}} qL *> d1p *> r) ->
  (forall r, const 0 <* d1a <{{QLp}} qL *> r -[ tm ]->+ const 0 <* d1a <* pfx {{Qmid}}> r) ->
  (forall l r, l <* pfx {{Qmid}}> d1p *> r -[ tm ]->* l <* d0 <* pfx {{Qmid}}> r) ->
  (forall l r, l <* pfx {{Qmid}}> sh *> r -[ tm ]->* l <* d0 <* qRp {{QRp}}> r) ->
  Inductive72.ExtraRules_WF tm (Inductive72.side_binary_dec_ov1_rule d0 d1 d1a d1a (qL ++ sh) qRp QLp QRp).
Proof.
  intros Hc Ho Hr Hb r n. apply progress_rw_bec.
  simpl_tape.
  eapply evstep_progress_trans.
  - apply (bec_carry_loop tm d1 d1p qL QLp Hc n (const 0 <* d1a) (sh *> r)).
  - eapply progress_evstep_trans.
    + apply Ho.
    + eapply evstep_trans.
      * apply (bec_return_loop tm d0 d1p pfx Qmid Hr n (const 0 <* d1a) (sh *> r)).
      * cbn. unfold s0. simpl_tape. apply Hb.
Qed.

Ltac solve_sbc7b_vm T0 bsz QL QR Qmid qL qR sh qRp d0 d1 d1p_r d1a pfx T :=
  apply bec7_halts_bridge;
  apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_SBC T0 bsz QL QR QL QR qL qR (qL ++ sh) qRp d0 d1 d1a) T);
  [ unfold Inductive72.Config_WF; cbn; constructor;
    [ eapply (prove_sbc_inc_WF _ d0 d1 d1p_r d1a qL qR QL QR); intros; unfold s0; simpl_tape; es
    | constructor;
      [ eapply (prove_sbc_ov1_bridged_WF _ d0 d1 d1p_r d1a pfx qL sh qRp QL Qmid QR); intros; unfold s0; simpl_tape; es
      | constructor ] ]
  | vm_cast_no_check (eq_refl true) ].
