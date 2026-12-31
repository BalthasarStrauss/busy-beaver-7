(* BEC7_2971.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2971) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2971_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA---_0RF0LE_1LA1LE_1LA1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA---_0LF0RE_1RA1RE_1RA1LG_0LB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2971_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA---_1LF0LE_0RD1LE_1LA1RG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA---_1RF0RE_0LD1RE_1RA1LG_0LB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2971_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0RG_1LB1LE_1LF0LE_1RA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0LG_1RB1RE_1RF0RE_1LA0RC_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2971_05 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA1RF_0RC0LE_1LA1LE_0RB0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA1LF_0LC0RE_1RA1RE_0LB0LG_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2971_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_---0LE_1RG0LF_1LE1LA_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD1LB_---0RE_1LG0RF_1RE1RA_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2971_11 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1LG_0RG1RE_0LC0LF_---1LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD1RG_0LG1LE_0RC0RF_---1RG_1RE0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2971_13 : ~halts (TM_from_str "1RB1RD_1RC0RC_0RD0RF_1LD0LE_1LA1LE_0RG0RD_---0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2971_16 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA0RG_1LE1LA_0LF0LE_1RF0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0RA0LG_1RE1RA_0RF0RE_1LF0LB_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2971_17 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RB_0RC1RE_1LF0RG_0LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0LB_0LC1LE_1RF0LG_0RD0RF_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2971_18 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RB_0RC1RE_1LF1RG_0LD0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0LB_0LC1LE_1RF1LG_0RD0RF_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2971_19 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RG_0RC1RE_1LF1RC_0LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0LG_0LC1LE_1RF1LC_0RD0RF_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2971_20 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RB_1LE1RF_1LC0LE_1RD0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LB_1RE1LF_1RC0RE_1LD0LG_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2971_21 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RB_1LE1RF_1LC0LE_1RD1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LB_1RE1LF_1RC0RE_1LD1RG_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2971_22 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RB_1LE1RF_1LC0LE_1RD1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LB_1RE1LF_1RC0RE_1LD1LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2971_23 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RB_1LE1RG_1LC0LE_1RD---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LB_1RE1LG_1RC0RE_1LD---_1LD0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat G E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2971_24 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RC_1LE0LD_0RE1LA_1RG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LC_1RE0RD_0LE1RA_1LG0LB_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
