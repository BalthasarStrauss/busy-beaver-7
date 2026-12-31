(* BEC7_2324.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2324) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2324_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD0LB_1LG0RE_0RE0RF_1LD---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD0RB_1RG0LE_0LE0LF_1RD---_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2324_01 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD0LC_1RE0RF_0LF1RC_---0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD0RC_1LE0LF_0RF1LC_---0LG_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2324_02 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD0LC_1RE1RF_1LF1RC_---1RB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD0RC_1LE1LF_1RF1LC_---1LB_1RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2324_03 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1LA0RE_1LD0RF_1RA0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1RA0LE_1RD0LF_1LA0LE_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2324_04 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1LA0RE_1RA0RF_1LD0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1RA0LE_1LA0LF_1RD0LF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2324_05 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RA0RE_1LF0RE_1LA---_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LA0LE_1RF0LE_1RA---_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2324_06 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RA0RE_1LF0RF_1LA0RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LA0LE_1RF0LF_1RA0LE_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2324_07 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RA0RE_1LF1LC_1LA---_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LA0LE_1RF1RC_1RA---_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2324_08 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RB0RE_1LF0RF_1LA0RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LB0LE_1RF0LF_1RA0LE_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2324_09 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RB0RE_1LG0RF_---0RE_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LB0LE_1RG0LF_---0LE_1RA1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2324_10 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RE0LD_1RE1RD_1LF0RE_1LA1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LE0RD_1LE1LD_1RF0LE_1RA1RC_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2324_11 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RE1LD_1LC1RF_1LF0RE_1LA1RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LE1RD_1RC1LF_1RF0LE_1RA1LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2324_12 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LA0RD_1RF0LE_1RF0RC_0RB0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RA0LD_1LF0RE_1LF0LC_0LB0RG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2324_13 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LA1LD_1LE1RE_0RF1RF_1LC0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RA1RD_1RE1LE_0LF1LF_1RC0LF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2324_14 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LF0LD_0RE1RD_0RC0LG_1LA---_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1RF0RD_0LE1LD_0LC0RG_1RA---_1LE0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E A [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2324_15 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LG0LD_0LE0LG_0RF0RE_1RA---_1RE1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2324_16 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD1LB_1LA1LE_1LD0RF_1RA0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD1RB_1RA1RE_1RD0LF_1LA0LE_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2324_17 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD1LB_1LA1LE_1RA0RF_1LD0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD1RB_1RA1RE_1LA0LF_1RD0LF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat E A [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2324_18 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RC_0LG1LE_1LF0RE_0LA1LD_0RA1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2324_19 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RC_1LE1RD_0RG1LF_1LG0LB_0LA0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G C [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2324_20 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RE_0LA1LD_0RF0RE_0RG1RG_0LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2324_21 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RE_0LA1LD_0RF0RE_1RG0LD_1LF0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2324_22 : ~halts (TM_from_str "1RB0LA_1RC---_0LD1RG_1RE0RD_1LE1LF_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0RD1LG_1LE0LD_1RE1RF_0RA0LA_0LF0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2324_23 : ~halts (TM_from_str "1RB0LA_1RC---_0LD1RG_1RE0RD_1LE1LF_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0RD1LG_1LE0LD_1RE1RF_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2324_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_1LE0RG_0LF0LE_0RA1RD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_1RE0LG_0RF0RE_0LA1LD_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
