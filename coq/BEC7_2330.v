(* BEC7_2330.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2330) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_00 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD0RC_0LB0RG_1RA1LF_0LA1RB_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_01 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RG_0LA1LE_---1LA_1RD1LD_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2330_02 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD1RC_0RE1RF_1LE0LA_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_0LD1LC_0LE1LF_1RE0RA_1LA0LG_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_03 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RC_0LG1LE_0LF0RE_1LG---_0LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_04 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RC_0LE0RG_1LB0LF_0LA1RE_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_05 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RC_0LE0RG_1LB0LF_0LA1RE_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2330_07 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RC_1RG1LE_---1LF_1LC0RB_0LA1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F C [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_08 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD0RD_0LE1RB_1LB0LF_0LA1LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_09 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD1RB_0LE1LG_---0LF_0LA1LD_1LF0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [1] [1] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2330_10 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RC_1RG1LE_---1LF_1LC0LA_1LB1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F C [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_11 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RF_0LA1LE_1LG1LC_0RE0RF_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2330_12 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD0RF_1LE1RB_1LE1LA_0RG1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_0LD0LF_1RE1LB_1RE1RA_0LG1LC_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_13 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0LA1LA_0RD0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0RA1RA_0LD0LF_1LG0LA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2330_14 : ~halts (TM_from_str "1RB0LA_1RC1RC_0LD0RC_0RA0LE_1LA1LF_1LE1LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD0LF_0LA1LE_---1LC_1RB1RG_1LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD1LF_0LA1LE_---1LC_0RA1RG_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2330_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD1LF_0LA1LE_---1LC_1RF1RG_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_20 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD0RF_0LE0RB_0LF---_0LA1LG_0RC1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_21 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RE_1LA0RF_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LE_1RA0LF_0LE0LG_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_22 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RF_0LD---_1LA0RG_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LF_0RD---_1RA0LG_0LF0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2330_23 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RC_0RF1LE_1LG1LF_1LC1LA_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2330_24 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1LE_1RG1LA_1RG0RF_---0RD_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1RE_1LG1RA_1LG0LF_---0LD_1LC0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
