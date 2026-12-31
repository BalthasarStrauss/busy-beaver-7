(* BEC7_2487.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2487) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2487_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LG_1LB1LC_1RA---_0LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2487_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LG_1LB1LC_1RA---_0LD0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2487_02 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE1RG_1LB1LC_1RA---_0LB0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [1;0;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [0;0;0;1] [1;1;0;0] (@nil Sym) [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2487_03 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE1RG_1LB1LC_1RA---_0LB0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2487_04 : ~halts (TM_from_str "1RB0RA_0RC0LG_0RD0LD_1LE1RA_1LF0RC_1LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_0LD0RD_1RE1LA_1RF0LC_1RG---_0RB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_07 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LB1RD_1RE0RF_1LF0RA_---1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RB1LD_1LE0LF_1RF0LA_---1RB_0RB0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_08 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD---_0RE1LB_1RF1RE_1LD0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD---_0LE1RB_1LF1LE_1RD0LA_0RB0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_09 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0LB_1RE0RF_1LF0RA_---1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD0RB_1LE0LF_1RF0LA_---1RB_0RB0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_11 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1LF_1RE0RG_1LC0RA_---0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD1RF_1LE0LG_1RC0LA_---0RG_0RB1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_12 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1LF_1RE1RD_1LC0RA_---0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD1RF_1LE1LD_1RC0LA_---0RG_0RB0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_13 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1RD_1RE0RF_1LF0RA_---1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD1LD_1LE0LF_1RF0LA_---1RB_0RB0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_15 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD1RD_1RE0RF_1LF0RA_---1LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1LD1LD_1LE0LF_1RF0LA_---1RB_0RB1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=0111 *)
Lemma bec7_2487_16 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD0RF_1LE0LD_0LG1LF_0LE1LC_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D B [0] [1] [0;0;0;1] [0;1;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;1] [0;1;1;1] [1;1;1;0] [0;1;1] [0] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2487_17 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LG_0LE1LD_1RA1LF_0LC0LD_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2487_18 : ~halts (TM_from_str "1RB0RA_0RC0RA_1RD0LG_0LE1LD_1RA1LF_0LD0RA_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2487_19 : ~halts (TM_from_str "1RB0RA_0RC0RA_1RD0LG_0LE1LD_1RA1LF_0LD0RB_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2487_20 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RE_1LE0LG_1LF0LC_1RA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD0LE_1RE0RG_1RF0RC_1LA1RB_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [1;1;1;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;1;0;0] [0;1;0;1] [1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2487_22 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RE_1LE1LG_1LF0LC_1RA1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD0LE_1RE1RG_1RF0RC_1LA1RB_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C E [0] [1] [1;1;0;1] [1;0;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;0;1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2487_24 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0RE_1LE0RE_1LG0LF_1LD---_1RA1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E A [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
