(* BEC7_2555.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2555) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_00 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_1RG1LE_1RC0LE_0RC1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_1LG1RE_1LC0RE_0LC1LA_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2555_01 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_0LE---_1LF0LA_1LB1LD_0RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2555_02 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_0LE---_1LF0LA_1LB1LD_0RE0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2555_03 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_0LE---_1LF0LA_1LB1LD_0RE1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2555_04 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_0LE---_1LF0LA_1LB1LD_0RE1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2555_05 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_1LE---_1LF0LE_1LB0LD_0RE0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2555_06 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_1LE---_1LF0LE_1LB0LD_0RE1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2555_07 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_1LE---_1LF0LE_1LB1LA_0RE1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2555_08 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_1LE1LF_0LF1RB_0LC1LB_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_09 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0LF_0RG1LE_1RC0LE_---1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0RF_0LG1RE_1LC0RE_---1LD_0LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_10 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RB_---1LE_0RF0LE_0LA1RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LB_---1RE_0LF0RE_0RA1LG_0RC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_11 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG0LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG0RF_1RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_12 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG0LF_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG0RF_1LA1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_13 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG1LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG1RF_1RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_14 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG1RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG1LA_1RF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_15 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_16 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_17 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_0RG1LE_1RC0LE_0RC0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_0LG1RE_1LC0RE_0LC0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_18 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_0RG1LE_1RC0LE_0RC1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_0LG1RE_1LC0RE_0LC1RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2555_19 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_0RG1LE_1RC0LE_0RC1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0LF_0LG1RE_1LC0RE_0LC1LA_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2555_20 : ~halts (TM_from_str "1RB0RD_1RC0LG_1RD1RC_1LE0RC_1LA0LF_1LB1LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [1] [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2555_22 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0RG_0RF0LE_0LA0LD_1RA---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0LG_0LF0RE_0RA0RD_1LA---_0RA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2555_23 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD1RG_0RF0LE_0LA0LD_1RA---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD1LG_0LF0RE_0RA0RD_1LA---_1LC1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2555_24 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD1RG_0RF0LE_0LA0LD_1RA---_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD1LG_0LF0RE_0RA0RD_1LA---_1LC1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
