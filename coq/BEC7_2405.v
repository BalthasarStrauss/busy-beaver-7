(* BEC7_2405.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2405) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=1110 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2405_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1RB_1LE1RF_0LF1LA_1RC1LG_---1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=111 *)
Lemma bec7_2405_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RC_1LE1RE_0LC0LF_1LG1RD_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [0] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RA_1LA0RB_1LF0LE_0RD0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LA_1RA0LB_1RF0RE_0LD0RG_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RC_1LA---_0LF0LE_0RG1LF_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LC_1RA---_0RF0RE_0LG1RF_0LB1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RE_1LA0RB_1LF0LE_0RD0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LE_1RA0LB_1RF0RE_0LD0RG_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RF_1LA---_1LB0LE_1LE0RG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LF_1RA---_1RB0RE_1RE0LG_0RB1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RF_1LA---_1LB0LE_1LE0RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LF_1RA---_1RB0RE_1RE0LG_1RD1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RF_1LA---_1LF0LE_0RC0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LF_1RA---_1RF0RE_0LC0RG_1RF1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LA1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RA1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RA_1RB0LE_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LA_1LB0RE_---1LG_0RG0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RA_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LA_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RA_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LA_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LA_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RA_---1LG_0RG0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_17 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LE_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RE_---1LG_0RG0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_20 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0RC_0RE1LF_1RC0LG_1LA---_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_21 : ~halts (TM_from_str "1RB0LE_0RC1RC_0RD0RC_0LE0LA_1LF0LG_1LA---_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2405_22 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0RC_0RB0RA_1LF0LG_1LA---_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2405_23 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_0RE0LB_1LF0LA_1LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LG_0LE0RB_1RF0RA_1RA0RA_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2405_24 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_1LA0RD_0RF0LA_1RG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD---_1RA0LD_0LF0RA_1LG0LA_0RD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
