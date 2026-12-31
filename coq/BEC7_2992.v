(* BEC7_2992.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2992) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2992_00 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD---_0RE1LD_1LF0LD_1LA1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD---_0LE1RD_1RF0RD_1RA1LG_0LB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2992_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD---_1LA1LD_1LF0LD_1LA1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD---_1RA1RD_1RF0RD_1RA1LG_0LB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2992_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1LE0LE_0RF0LD_1LA1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LG_1RE0RE_0LF0RD_1RA1LE_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2992_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1LE0LE_0RF0LD_1LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LG_1RE0RE_0LF0RD_1RA1LG_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2992_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1LE0LE_1RF0LD_0RA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LG_1RE0RE_1LF0RD_0LA1RB_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2992_09 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0LF_---1RA_1LF1RC_0RG1LE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD0RF_---1LA_1RF1LC_0LG1RE_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2992_10 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RG_---1RA_1LF1RC_1RE0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1LG_---1LA_1RF1LC_1LE0RG_0LB0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2992_11 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD---_1LA0RE_1LE0LF_0RG1LA_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD---_1RA0LE_1RE0RF_0LG1RA_1RC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2992_12 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD---_1LA0RE_1LF0LF_0RG1LA_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD---_1RA0LE_1RF0RF_0LG1RA_1RC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2992_13 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RG_0RD1LA_1LD0LE_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LG_0LD1RA_1RD0RE_1LA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2992_14 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RG_1RB1LA_1LD0LE_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LG_1LB1RA_1RD0RE_1LA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2992_15 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RG_1RB1LA_1LD0LE_1RD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LG_1LB1RA_1RD0RE_1LD0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2992_16 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RG_0RD1LA_1LD0LE_1RA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1LG_0LD1RA_1RD0RE_1LA0LB_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=001 *)
Lemma bec7_2992_17 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD---_1LE0RB_1LA1LE_0RD1LG_0LG1LA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0] [0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2992_18 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD0LC_1LE1LB_0RB1LC_0RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD0RC_1RE1RB_0LB1RC_0LG1LA_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2992_20 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD0LD_1LE1LD_1RF0LD_0LG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD0RD_1RE1RD_1LF0RD_0RG0LA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [0] [1;1;1;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;1;0;0] [1;1;0;1] [1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)
