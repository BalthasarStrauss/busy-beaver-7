(* BEC7_2621.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2621) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE---_1RB0LE_1LG1RA_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE---_1LB0RE_1RG1LA_0LE1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE---_1RB0LE_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE---_1LB0RE_1LA0RB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE---_1RB0LE_1RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE---_1LB0RE_1LA0RB_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE---_1RB0LE_1RA0LG_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE---_1LB0RE_1LA0RG_0LA1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE---_1RB0LE_1RA0LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE---_1LB0RE_1LA0RG_0LE1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_05 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LA_0RD0LE_1LB1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RA_0LD0RE_1RB1LA_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LA_0RD0LE_1LB1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RA_0LD0RE_1RB1LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_07 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LA_0RD0LE_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RA_0LD0RE_1LA0RB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_08 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LA_0RD0LE_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RA_0LD0RE_1LA1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LB_1RB0LE_1RC1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RB_1LB0RE_1LC1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0LB_1RB0LE_1RC1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0RB_1LB0RE_1LC1LA_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0RC_1RB0LE_1LB1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0LC_1LB0RE_1RB1LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_12 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0RC_1RB0LE_1RA0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0LC_1LB0RE_1LA0RB_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0RC_1RB0LE_1RA1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0LC_1LB0RE_1LA1LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_14 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE0RC_1RB0LE_1RE1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE0LC_1LB0RE_1LE1LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_15 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1LC_1RB0LE_1LD1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1RC_1LB0RE_1RD1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_16 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1LC_1RB0LE_1LD1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1RC_1LB0RE_1RD1LA_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_17 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1LC_1RB0LE_1RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1RC_1LB0RE_1LA0RD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_18 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1LC_1RB0LE_1RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1RC_1LB0RE_1LA0RD_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_19 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1RC_1RB0LE_1RC1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1LC_1LB0RE_1LC1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_20 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1RC_1RB0LE_1RC1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1LC_1LB0RE_1LC1LA_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_21 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1RF_1RB0LE_1LD1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1LF_1LB0RE_1RD1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_22 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1RF_1RB0LE_1RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1LF_1LB0RE_1LA0RD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2621_23 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_1LE1RF_1RB0LE_1RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_1RE1LF_1LB0RE_1LA0RD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2621_24 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RA_1RF0LE_0RC1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LA_1LF0RE_0LC1LF_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
