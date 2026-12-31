(* BEC7_2331.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2331) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2331_00 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD0LD_0RE1RB_1LE0LA_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD0RD_0LE1LB_1RE0RA_1LG0LB_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2331_01 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD1RC_0RE1LA_1LE1RD_1RG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD1LC_0LE1RA_1RE1LD_1LG0LB_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2331_02 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_0LG1LA_1RD0RB_1RB0RE_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_03 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_0RE1LA_---0RA_1LB1RG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0RE_0LE1RA_---0LA_1RB1LG_1LB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_0RE1LA_---0RA_1RA1RG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0RE_0LE1RA_---0LA_1LA1LG_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_05 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_0RE1LA_---0RA_1RG0LB_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0RE_0LE1RA_---0LA_1LG0RB_1LB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_06 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0LE_0RE1LA_---0RA_1RG1RG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0RE_0LE1RA_---0LA_1LG1LG_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=101 *)
Lemma bec7_2331_07 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RA_0LA0LE_---1LD_0RG1RA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LA_0RA0RE_---1RD_0LG1LA_0RG0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_08 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RC_0LE1LA_0RC0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LC_0RE1RA_0LC0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2331_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RC_1RB1LE_---1LC_1RG1LG_0LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_10 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RC_1RB1RE_1LF0LD_0LA1LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2331_11 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RC_1RF1LE_---1LC_0LA0RG_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2331_12 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_0RF1LA_---0RD_0RG1LE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_0LF1RA_---0LD_0LG1RE_0RB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2331_13 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_0RF1LA_---0RD_0RG1LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_0LF1RA_---0LD_0LG1RE_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2331_14 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD0RC_1RE1LD_1RF1LA_0RG---_0LC0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2331_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LE_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_16 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_0RE1LA_---0RF_1RB0RC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_0LE1RA_---0LF_1LB0LC_1RB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_17 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_0RE1LA_---0RF_1RB0RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_0LE1RA_---0LF_1LB0LC_1LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_0RE1LA_---0RF_1RB0RC_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_0LE1RA_---0LF_1LB0LC_1LF1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_1RB1LA_1RB0RF_0RD---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_1LB1RA_1LB0LF_0LD---_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_1RB1LA_1RB0RF_0RD---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_1LB1RA_1LB0LF_0LD---_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_21 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_1RB1LA_1RB0RF_0RD---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_1LB1RA_1LB0LF_0LD---_1LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_22 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_1RB1LA_1RB0RF_0RD---_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_1LB1RA_1LB0LF_0LD---_1LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_23 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0LE_1RB1LA_1RB0RF_0RD---_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0RE_1LB1RA_1LB0LF_0LD---_1LE1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2331_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RC_1RB1LE_---1LF_1LG0LD_0LA1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
