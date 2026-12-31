(* BEC7_2519.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2519) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2519_00 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RF_0LD0LE_1RA1LE_0LF0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LF_0RD0RE_1LA1RE_0RF0LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2519_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0RF_---1LE_1RC0LE_1RA1RG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0LF_---1RE_1LC0RE_1LA1LG_0RB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=011 *)
Lemma bec7_2519_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LE_1LB0RB_---1LF_0LB0LG_1RA0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C C [0] [1] [0;0;1] [0;1;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LA_0RF1LE_1RD0LE_0LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0RA_0LF1RE_1LD0RE_0RC1LG_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2519_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1LB0LE_1LC0LE_0LA0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0LF_1RB0RE_1RC0RE_0RA0LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2519_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RF0LE_1LC0LD_0LA0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0LF_1LF0RE_1RC0RD_0RA0LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2519_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_1LE0LF_1RB1LD_1LA0LE_1RE1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LC_0RE0LF_1LF1RF_1LC1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RC_0LE0RF_1RF1LF_1RC1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=111 *)
Lemma bec7_2519_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LF_1RE0RE_1LC0RG_1RA1LG_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RF_1LE0LE_1RC0LG_1LA1RG_1LF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C G [0] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_09 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LF_0LE1LG_1RA0RF_0LC---_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_10 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LF_0LE1LG_1RA0RF_0LC---_1LC1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_11 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LF_0LE1LG_1RA0RF_0LC---_1RD1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_12 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE0RE_1RA1LF_1LD1LC_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_13 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE0RF_1RA1LF_1LD1LC_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2519_14 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE1LF_1RA1LD_1LC0RD_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C B [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_15 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE1LF_1RA1LD_1RD1LC_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2519_16 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0LG_0LE1LF_1RA1LD_1RD1LC_0LF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_17 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD0RE_0LE0RF_1RA1LF_0LG1LC_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_18 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE0RC_1RA1LC_0RE0LG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_19 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE0RC_1RA1LC_1LD0LG_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_20 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE0RE_1RA1LC_0RE0LG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2519_21 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE0RE_1RA1LC_1LD0LG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2519_22 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LD1RA_1LE0LG_0RC0LF_1LE1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_1RD1LA_1RE0RG_0LC0RF_1RE1RC_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
