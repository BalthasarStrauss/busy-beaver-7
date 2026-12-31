(* BEC7_2501.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2501) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2501_00 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RE0LE_1RA1LF_0LG0LB_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2501_01 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RG0LE_0LG1LF_0LB0RG_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2501_02 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RG0LE_1RA1LF_1LD0LB_1RA0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2501_03 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LE_1RE0LD_1RF1LG_0LC0RA_1LC0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2501_04 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LF_1RF0RE_0LC0RA_1RE1LG_1LC0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2501_05 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RE0LD_1RF0RC_0LC0RA_1LC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2501_06 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RE0LD_1RF1LC_0LC0RA_1LC1LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2501_07 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RG1LE_1LF1RF_1LC0LD_1RA0RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2501_08 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RG1LE_1LF1RF_1LC0LD_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2501_09 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RG1LE_1RC1RF_1LC0LD_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_10 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LF_1RB0LG_1LD0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_11 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LF_1RB0LG_1LD1RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_12 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LF_1RB0LG_1RC0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_13 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LF_1RG0LG_1RC0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_14 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LG_1RB0LG_1LD0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_15 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LG_1RB0LG_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2501_16 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1RA_1LE1LD_0LF1LG_1RG0LG_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2501_17 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RA_0LE0RC_0LF0LB_1RD1LG_1LF0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2501_18 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RA_0LE0LB_1LF1LG_1RA1LE_0LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2501_19 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RA_0LE0LB_1LF1LG_1RA1LE_1LC0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2501_20 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1LE_0LC1RA_1RF1LC_1LG0LF_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2501_21 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1LE_0LC1RA_1RF1LE_1LG0LF_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2501_22 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1LE_0LE1RA_1RF1LE_1LG0LF_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F A [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2501_23 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1LF_0LE0RA_0LA1LE_1LC1RG_1LF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2501_24 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1RE_0LE1RA_1RF1LE_1LG0LF_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
