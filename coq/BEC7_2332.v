(* BEC7_2332.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2332) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2332_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RE_0RA1LE_0RB0LF_0LD---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LE_0LA1RE_0LB0RF_0RD---_1RA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LC_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_02 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RC_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LC_1LA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_03 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LC_1LE0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_04 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RC_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LC_1LE1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_05 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LD_1RB1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_06 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RD_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LD_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_07 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LD_1LE0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_08 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RA0RD_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LA0LD_1LE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LC_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_10 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RC_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LC_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_11 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LC_1LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_12 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RC_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LC_1LE1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_13 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RD_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LD_1RB1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_14 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RD_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LD_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LD_1LE0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2332_16 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LE_---1LA_1RB0RF_0RE0RD_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1RE_---1RA_1LB0LF_0LE0LD_1LE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2332_17 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RE_---1LE_0RB0LF_1RB0LD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LE_---1RE_0LB0RF_1LB0RD_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2332_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_---1LE_0RB0LF_0RB0LD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_---1RE_0LB0RF_0LB0RD_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=101 *)
Lemma bec7_2332_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RF_0LA0LE_---1LD_0LF0RA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LF_0RA0RE_---1RD_0RF0LA_0LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0;0] [1;0;1] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;1] [1;1;1] [1;0;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2332_20 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_0LD0RF_1RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_0RD0LF_1LC0LG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2332_21 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_0LD0RF_1RC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_0RD0LF_1LC0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2332_22 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_0LD0RF_1RC1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_0RD0LF_1LC1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2332_23 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_0RC0RF_1RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_0LC0LF_1LC0LG_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2332_24 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD1RE_1LA0RD_0RC0RF_1RC0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD1LE_1RA0LD_0LC0LF_1LC0LG_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.
