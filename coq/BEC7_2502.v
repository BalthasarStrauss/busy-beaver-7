(* BEC7_2502.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2502) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2502_00 : ~halts (TM_from_str "1RB0RA_1RC0LA_0LD0RF_1LE1LD_1RF0LC_0LB1RG_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2502_01 : ~halts (TM_from_str "1RB0RA_1RC0LA_1RD1LE_0LC0RA_1LC0LF_0LG0LD_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_02 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD---_1LF0RE_1LD0RA_0RG0LB_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD---_1RF0LE_1RD0LA_0LG0RB_0LE1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_03 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD1LC_1RE0LE_1RA1LF_1LA0LG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2502_04 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD1RG_1LE1LD_0LF1LB_1RB0LB_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2502_05 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD1RG_1LE1LD_0LF1LF_1RB0LB_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_06 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_---1LE_0RF0LB_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_---1RE_0LF0RB_0LG1LF_0RB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_07 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_---1LE_0RF0LB_1RG1RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_---1RE_0LF0RB_1LG1LF_1RD1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_08 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_0RA1LE_0RF0LB_0RG1RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_0LA1RE_0LF0RB_0LG1LF_0RB1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_09 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_0RB1LE_0RF0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_0LB1RE_0LF0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_10 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_0RE1LE_0RF0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_0LE1RE_0LF0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_11 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_1LE1LE_0RF0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_1RE1RE_0LF0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_12 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD---_1RC1LE_0RF0LB_0RG1RF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD---_1LC1RE_0LF0RB_0LG1LF_0RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_13 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1LG_0RB1LE_0RF0LB_0RC1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1RG_0LB1RE_0LF0RB_0LC1LF_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_14 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1LG_1LE1LE_0RF0LB_0RC1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1RG_1RE1RE_0LF0RB_0LC1LF_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2502_17 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD0RA_0RE0LE_1LG1LF_0LB---_1LB0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2502_18 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD0RA_0RG0LE_1LB1LF_1LD---_1LE0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_19 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD1LC_1RE0LE_1RA1LF_0LG0LB_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2502_20 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD1LC_1RE0LE_1RA1LF_0LG1LA_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2502_21 : ~halts (TM_from_str "1RB0RA_1RC0LD_0RD0LC_1LE1RG_1LF0LD_1RA0LC_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2502_22 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RF_1LF0LE_1LD0RG_1RA1LE_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F A [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2502_23 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RF_1LF0LE_1LD1LB_1RA1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2502_24 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1RG_1LF0LE_1LD1LB_1RA1LE_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.
