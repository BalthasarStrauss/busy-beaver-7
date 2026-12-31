(* BEC7_2728.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2728) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2728_01 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RD_1LB0RD_1LF0LE_0LG---_0RC1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_02 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0LF0RA_0RD0LA_1LG1LF_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0RB0RA_0RD0LF_1RB0LG_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1LA0RA_0RD0LF_1LC0LG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1LA0RA_0RD0LF_1RB0LG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_0LF0LE_0LG---_0RC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2728_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RF0RA_0RD0LA_---1LG_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2728_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LD1LA_1LA0RD_0RG0LF_1LG---_1LC0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2728_09 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD0RC_0LA0RC_1LF0LG_1LA1LA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2728_10 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD0RC_0LA0RD_1LF0LG_1LA1LA_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2728_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LA0LD_1RE---_1LA0LC_1RG1LG_1LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2728_12 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LA1LD_1LE---_1LA0LC_1RG1LG_1LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2728_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD0LB_1RE0RE_1LC0RG_0LA---_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD0RB_1LE0LE_1RC0LG_0RA---_1LE0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)
Lemma bec7_2728_14 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD0RB_1LE---_1LF0LD_1LA0LB_0RA1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [1] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2728_15 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA0LD_0RF0LB_1LC0RF_0LF0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2728_16 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1RA0LF_1RC1RE_0LD1RC_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1LA0RF_1LC1LE_0RD1LC_1RF1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2728_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_0LA0RD_1LF0RF_1LD0LG_1LE0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2728_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LG_0LA0RD_1LF0RF_1LD0LG_1RD0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2728_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RF_0LE0LA_0RG1RC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LF_0RE0RA_0LG1LC_0RA1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;1] [1] [1] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2728_20 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RF_0LE0LA_0RG1RC_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LF_0RE0RA_0LG1LC_1LA1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;1] [1] [1] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
