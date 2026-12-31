(* BEC7_2313.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2313) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LA1RC_1RF1RF_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RA1LC_1LF1LF_0RD0LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LA1RC_1RF1RF_1LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RA1LC_1LF1LF_1RD0LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LD0LA_1RF0LB_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RD0RA_1LF0RB_1LB0LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2313_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LA0LB_1RF0LD_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LD_1RA0RB_1LF0RD_1LB0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LA1RE_1RF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LD_1RA1LE_1LF0RD_1LB0LG_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2313_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_1RD0LA_0LE1RF_1LE1LA_0RG0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1LD0RA_0RE1LF_1RE1RA_0LG0LF_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2313_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RD_1LE0RG_0LF0LG_1LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LD_1RE0LG_0RF0RG_1RA0LF_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RE_1LE0RD_1LA1RG_0RG0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LE_1RE0LD_1RA1LG_0LG0RF_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_08 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA---_0RA---_1LB1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA---_0LA---_1RB1LG_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA---_0RA0RD_1LC1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA---_0LA0LD_1RC1LG_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA0LB_0RA---_1RA1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA0RB_0LA---_1LA1LG_0RD0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1LA_0RF---_1RG0RE_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1RA_0LF---_1LG0LE_0LC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RA_0RA---_1LB1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LA_0LA---_1RB1LG_0RD0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RA_0RA---_1RG1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LA_0LA---_1LG1LG_0RD0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RF_0RA---_1LD1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LF_0LA---_1RD1LG_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_1LA1RF_0RA---_1RG0LD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_1RA1LF_0LA---_1LG0RD_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_16 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RA1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LA1LE_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_17 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LE0RB_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_18 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RD_1LA1LE_1RB0RG_1RE1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LD_1RA1RE_1LB0LG_1LE1LE_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2313_19 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB0RG_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB0LG_1RG1LF_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_20 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB1RG_---1RA_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB1LG_---1LA_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2313_21 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB1RG_0RA1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB1LG_0LA1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2313_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LF0RG_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RF0LG_1RG1LF_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2313_23 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0RE_0RG1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0LE_0LG1LF_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2313_24 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0RE_0RG1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0LE_0LG1LF_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
