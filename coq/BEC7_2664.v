(* BEC7_2664.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2664) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=1110 *)
Lemma bec7_2664_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_1LD1LB_1RE0RF_1RF0RF_0RA1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_1RD1RB_1LE0LF_1LF0LF_0LA1LE_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [1] [0;1;1;0] [1;1;1;0] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [1;1;1;0] [1;0;1;1] [1;1;1] [1] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2664_02 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LD0RF_1RF1LE_1LB0RC_1RE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0RD0LF_1LF1RE_1RB0LC_1LE1LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2664_03 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_0RG0RA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_0LG0LA_0RA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2664_04 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_0RG1RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_0LG1LC_0RA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2664_05 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_0RG1RC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_0LG1LC_1RE0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2664_06 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_0RG1RC_1RE---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_0LG1LC_1LE---_0RA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2664_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_0RG1RC_1RE---_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_0LG1LC_1LE---_1RF0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_08 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1LF0RA_1RC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1RF0LA_1LC1LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_09 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1LG1RC_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1RG1LC_1LE---_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_10 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RF0RA_1RC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LF0LA_1LC1LG_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_11 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RG0RA_1RE---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LG0LA_1LE---_1LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_12 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RG1RC_1RE---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LG1LC_1LE---_1RD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_13 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RG1RC_1RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LG1LC_1LE---_1RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_14 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RF1RE_1RG1RC_1RE---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LF1LE_1LG1LC_1LE---_1LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1RG0RF_---1LB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LG1LE_1LG0LF_---1RB_1LC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_16 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1RG1RF_---0RD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LG1LE_1LG1LF_---0LD_1LC1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_17 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1LG1RC_1LC---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1RG1LC_1RC---_1RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_18 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1RG0RA_1LC---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1LG0LA_1RC---_1LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_19 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1RG1RC_1LC---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1LG1LC_1RC---_1RD0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_20 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1RG1RC_1LC---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1LG1LC_1RC---_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_21 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_1RF1RE_1RG1RC_1LC---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_1LF1LE_1LG1LC_1RC---_1LC0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2664_22 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD---_1RE1LD_0RE0LF_0RG0LD_1RG1RA") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2664_23 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0LG_1LA0LE_1RC0RF_1RG0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0RG_1RA0RE_1LC0LF_1LG0LB_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
