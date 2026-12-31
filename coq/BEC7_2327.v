(* BEC7_2327.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2327) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_00 : ~halts (TM_from_str "1RB0LA_1RC0LB_1LD0RF_0LB1LE_0LA0LB_---0RG_0RC1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_01 : ~halts (TM_from_str "1RB0LA_1RC0LB_1LD0RF_1RD1LE_0LA0LB_---0RG_0RC1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2327_02 : ~halts (TM_from_str "1RB0LA_1RC0LB_1RD1RC_0LE1LC_1LA0RF_0RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RB_1LD1LC_0RE1RC_1RA0LF_0LG---_1RD0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat C A [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2327_03 : ~halts (TM_from_str "1RB0LA_1RC0LB_1RD1RC_0LE1RC_1LA0RF_0RG---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RB_1LD1LC_0RE1LC_1RA0LF_0LG---_1RD0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat C A [1] [0] [0;0;0] [1;0;1] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;1] [1;1;1] [1;0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2327_04 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RD_1RG0RE_0RF---_1RG0LB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LD_1LG0LE_0LF---_1LG0RB_1RA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2327_05 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_---1LE_1RF0RG_1LA0RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_---1RE_1LF0LG_1RA0LE_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2327_06 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1RF_0LC1RE_1LA0RD_0RE0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1LF_0RC1LE_1RA0LD_0LE0LG_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_08 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD0RG_1LE1LG_1LF---_0LA0LB_0RC0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [0;0;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_09 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RG_1LE0RC_1LF---_0LA1LB_0LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [1] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [0;1;1] [1;1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_10 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RE_0LB1LC_0LA1LF_0RC1LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2327_11 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD---_1RE0RF_0LB1LF_1LG1LC_1RA1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2327_12 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LD0RC_1RG1LE_---1LF_1LC0LA_0LB1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2327_13 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD---_1RE0RA_0LF1LG_1RA0LE_1LF0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;1;1] [0;1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2327_14 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0LE_---1LA_1RB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0RE_---1RA_1LB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2327_15 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD0LE_0LA1LA_0RD0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD0RE_0RA1RA_0LD0LF_1LG0LA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_16 : ~halts (TM_from_str "1RB0LA_1RC0RB_1LD1LF_0LA1LE_1RG1LC_---0LG_0RC1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2327_18 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1RG_0LA1LE_---1LF_1LC0LA_1RD1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D G [1] [1] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2327_19 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LB1RG_1RE---_1LE1LF_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_0RB1LG_1LE---_1RE1RF_0RA0LA_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2327_20 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LB1RG_1RE---_1LE1LF_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_0RB1LG_1LE---_1RE1RF_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2327_21 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0LE_0LA1LA_0RD0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0RE_0RA1RA_0LD0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2327_22 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0LE_0LA1LA_1LB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0RE_0RA1RA_1RB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2327_23 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RC_0LE1LA_1RF---_0RG1RC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LC_0RE1RA_1LF---_0LG1LC_0RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2327_24 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RC_0LE0RB_0LF---_0RG1LF_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
