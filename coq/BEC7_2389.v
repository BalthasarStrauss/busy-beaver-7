(* BEC7_2389.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2389) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1LD1RA_0RC---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1RD1LA_0LC---_0RB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA0LD_0RC---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA0RD_0LC---_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA0LD_0RC---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA0RD_0LC---_0RB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA0RB_0RC---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA0LB_0LC---_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA0RB_0RC---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA0LB_0LC---_0RB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA0RG_0RE---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA0LG_0LE---_0RB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0RE0LA_1RA1RA_0RC---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LG_0LE0RA_1LA1LA_0LC---_0RB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2389_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LF_---0LE_1RA1LE_0RG0RC_0LG1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2389_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RE_0LA1LE_0RB0LA_1LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LE_0RA1RE_0LB0RA_1RD0LG_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2389_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD0RG_1LA1LE_1LA1LF_0LA---_0RC0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2389_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RA_1LE0LG_1LF---_1RC0LF_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LA_1RE0RG_1RF---_1LC0RF_0LF0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2389_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LE1LD_1RF1RC_1RE0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LA_0RE1RD_1LF1LC_1LE0LA_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2389_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LF1RE_0LA---_1RF0RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_0RF1LE_0RA---_1LF0LB_1RD1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2389_15 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0RF1RE_0LA1RC_1LC---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LE_0LF1LE_0RA1LC_1RC---_1LD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2389_16 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RG_0RE0LD_1RF---_0LG0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LG_0LE0RD_1LF---_0RG0LD_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2389_17 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RG_0RE0LD_1RF0LC_0LE0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LG_0LE0RD_1LF0RC_0RE0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2389_18 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RB_1RF1LE_1RG1LC_1LB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LB_1LF1RE_1LG1RC_1RB1LF_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2389_20 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1LB0LE_1LC1RF_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1RB0RE_1RC1LF_0RA0LB_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2389_24 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RE_1RE1LD_0RF0LA_0RE1LG_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
