(* BEC7_2462.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2462) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2462_00 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1LD_0LA1LA_1RB0RF_1LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2462_01 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1LD_0LA1LA_1RB0RF_1LD1RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2462_02 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1LD_0LA1LA_1RB0RF_1RC0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2462_03 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1LD_0LA1LG_1RB0RF_1LD0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2462_04 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1RF_1LE1LD_0LA1LG_1RB0RF_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2462_06 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1LD0LE_1RF0LA_0RF0LA_1RF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2462_07 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1LE0LG_1LE0LF_0RF0LA_1RF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2462_09 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RE_1LE0RD_1LF1RB_0RF0LA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LE_1RE0LD_1RF1LB_0LF0RA_0RF1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2462_12 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RA_1LE0RF_1LF0LG_1LG1RF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LA_1RE0LF_1RF0RG_1RG1LF_0RA1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2462_13 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RA_1LE0RF_1RF0LG_1LG1RF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LA_1RE0LF_1LF0RG_1RG1LF_0RA1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2462_15 : ~halts (TM_from_str "1RB0LG_1RC---_1LC0LD_0LA0RE_1RF0LD_0RB1RE_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RC0RD_0RA0LE_1LF0RD_0LB1LE_0RD1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [0;1;0] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2462_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LE_1RF0LE_0LA0RD_0RB1RD_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0RE_1LF0RE_0RA0LD_0LB1LD_0RE1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [1;0;0] [0;1;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2462_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0LA1LE_1LF0RF_0LA0RD_0LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2462_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0LA1LE_1LF0RF_0LA0RD_0LB1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2462_19 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0LA_1RD1LF_0LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2462_20 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0LA_1RD1LF_0LB1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2462_22 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RC1LE_0RE0LA_1RB0RD_1RE1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2462_23 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LG_0LD0RE_0RF1LA_1LG1RF_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RG_0RD0LE_0LF1RA_1RG1LF_0RA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2462_24 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RC_0LE1LF_1LB1LD_0LG1LG_0LA1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
