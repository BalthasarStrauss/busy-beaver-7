(* BEC7_2346.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2346) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_00 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RF_1LE1RA_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LF_1RE1LA_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_01 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RF_1LE1RE_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LF_1RE1LE_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_02 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD1RF_1LE1RE_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD1LF_1RE1LE_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2346_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD0RF_1LE1RD_1RA0LG_1LG---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_0LD0LF_1RE1LD_1LA0RG_1RG---_0RE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2346_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD1RF_1LE1RD_1RA0LG_1LB---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_0LD1LF_1RE1LD_1LA0RG_1RB---_0RE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2346_06 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD0RG_1LE0RD_0LB1LF_0LA---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD0LG_1RE0LD_0RB1RF_0RA---_0LC0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=11011 *)
Lemma bec7_2346_08 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD0RA_1LE1LB_1LA1LB_---1LG_1RC0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G A [1] [0] [0;1;0;1;1] [1;1;0;1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1;1] [1;1;0;1;1] [0;1;1;0;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_09 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_0RE0LD_0LA1LC_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_0LE0RD_0RA1RC_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_10 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LD0LE_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RD0RE_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_11 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LE---_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RE---_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LE---_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RE---_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_13 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LE0LA_0RD0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RE0RA_0LD0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_14 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_1LE0RG_1RB0LE_0RD1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_1RE0LG_1LB0RE_0LD1LA_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2346_15 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD0RB_1LE0RD_0LG1LF_0LA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD0LB_1RE0LD_0RG1RF_0RA---_0LC0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=11011 *)
Lemma bec7_2346_17 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD0RA_1LE1LB_1LA0RF_1RC0LF_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F A [1] [0] [0;1;0;1;1] [1;1;0;1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1;1] [1;1;0;1;1] [0;1;1;0;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_18 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RG_1LE---_1RF0LE_0RC0RA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LG_1RE---_1LF0RE_0LC0LA_0LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_19 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RG_1LE0RA_---0LF_1RB0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LG_1RE0LA_---0RF_1LB0RF_0LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_20 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RG_1LE0RA_0RF0LE_0LA---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LG_1RE0LA_0LF0RE_0RA---_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_21 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RG_1LE0RA_1RF0LE_0RC---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LG_1RE0LA_1LF0RE_0LC---_0LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_22 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RG_1LE0RF_---0LF_1RB0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LG_1RE0LF_---0RF_1LB0RF_0LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_23 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_1LE1RF_1RB0LE_---1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_1RE1LF_1LB0RE_---1LG_1LB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2346_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_1LE1RF_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_1RE1LF_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
