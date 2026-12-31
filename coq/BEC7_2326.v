(* BEC7_2326.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2326) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_00 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LD0LE_0LF0RE_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RD0RE_0RF0LE_0RA0LA_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_01 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LD0LE_0LF0RE_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RD0RE_0RF0LE_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_02 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LD0LE_0LF1RF_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RD0RE_0RF1LF_0RA0LA_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LD0LE_0LF1RF_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RD0RE_0RF1LF_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_04 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LE1LD_1LA0RF_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RE1RD_1RA0LF_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2326_05 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LE1LF_1LA0RA_1LF0RE_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RE1RF_1RA0LA_1RF0LE_1LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2326_06 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LE1LF_1LA0RA_1LF0RE_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RE1RF_1RA0LA_1RF0LE_1LD1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2326_07 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1LE1LF_1LA0RA_1LG0RE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1RE1RF_1RA0LA_1RG0LE_1RC1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2326_08 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RC_1RF1LE_0RG0LD_0RE1LA_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LC_1LF1RE_0LG0RD_0LE1RA_0LB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2326_09 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RC_1RG1LE_---1LF_1LC0LA_0LA1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F C [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2326_10 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RC_1RG1LE_---1LF_1LC0LA_0LF1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2326_11 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RC_1RG1LE_1RG1LF_1LC1LA_0LA1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2326_12 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_0LA1LD_0RF0RE_0LG1RF_0LD1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2326_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RF_0LA1LE_0LG1LC_0RE0RF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2326_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RF_0LA0RE_1RB0RF_1LC0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LF_0RA0LE_1LB0LF_1RC0RG_0LD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_15 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RA_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_16 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RA_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_17 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RA_1RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_18 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RE_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_19 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LE_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RE_0LD0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_20 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LE_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RE_1RC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2326_21 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LA0RE_1RB0RF_1LC0LG_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RA0LE_1LB0LF_1RC0RG_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2326_22 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0LG1RE_1LC0RF_0RC0RE_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0RG1LE_1RC0LF_0LC0LE_1RA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2326_23 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD0RC_1RG1LE_---1LF_1LC0LA_0LB1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2326_24 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD0RF_0LA1LE_0LG1LC_0RE0RF_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
