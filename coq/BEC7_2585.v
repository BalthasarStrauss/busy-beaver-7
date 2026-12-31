(* BEC7_2585.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2585) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2585_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0LB_1LB1LC_0RG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_0RE0RB_1RB1RC_0LG---_1RB1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [0] [0] [1;0;1;0] [1;1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2585_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0LB_1LB1LC_0RG---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_0RE0RB_1RB1RC_0LG---_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_02 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_0RE1RA_---1LF_1LG0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_0LE1LA_---1RF_1RG0LG_1LB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_0LA0LA_0LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_0RA0RA_0RE0LG_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_0RF0LE_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_0LF0RE_0RA0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_0RF0LE_0LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_0LF0RE_0RG0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_06 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_---0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_---0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_---1LG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_---1RG_0LG0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_---1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_---1LG_0RG0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_09 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LE0LG_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LG0RC_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_11 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LG0RF_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_12 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RG1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LG1RF_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_13 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_1RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_1LB1LG_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RF0LE_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LF0RE_0RA0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_15 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RD_1LE1RA_1RF0LE_0RC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LD_1RE1LA_1LF0RE_0LC0LG_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_17 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RE_1LD0LA_0LA1RA_0LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1LE_1RD0RA_0RA1LA_0RE0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2585_18 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LC_1LB1LA_1LC1RG_0RE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RC_1RB1RA_1RC1LG_0LE0LA_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2585_19 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD---_1LE0LB_1RA0LD_0RA1RE_0LF0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_20 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD0LC_1LE1RA_1RB0LE_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD0RC_1RE1LA_1LB0RE_1LG0LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_21 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD0RD_1LE1LF_1RB0LE_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD0LD_1RE1RF_1LB0RE_1LG0LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_22 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1LF_1LE1RG_1RB0LE_0RD0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1RF_1RE1LG_1LB0RE_0LD0LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_23 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_1LE1RA_1RB0LE_---0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_1RE1LA_1LB0RE_---0LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2585_24 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_1LE1RA_1RB0LE_---0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_1RE1LA_1LB0RE_---0LE_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
