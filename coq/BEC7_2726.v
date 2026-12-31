(* BEC7_2726.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2726) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2726_00 : ~halts (TM_from_str "1RB1LE_0LC1RA_---0LD_1RE0LC_1RF1LG_1LA0RF_1LA0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_01 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_0RE0LG_0LF0RB_1RA---_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_02 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_0RE0LG_0LF0RB_1RA---_1LE1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2726_03 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1LA0LF_1LA0RB_---1LG_1LD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2726_04 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1LE0LF_1LA0RB_1LD1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_05 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LA_1LF0RB_1LC0LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_06 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LA_1LF0RB_1LC1LG_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_07 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LA_1LF0RB_1LG0LA_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_08 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LA_1LF0RB_1LG0LA_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_09 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LA_1LF0RB_1RC1LG_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_10 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LD0RB_1LE0LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_11 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LD0RB_1LE1LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_12 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_---0LE_0RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_13 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE0LF_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_14 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE0LF_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_15 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE0LF_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_16 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE1RC_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_17 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE1RC_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_18 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0LG0RB_1LE1RC_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_19 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0RC0RB_1LE0LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_20 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_0RC0RB_1LE1LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_21 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_1LG0RB_---1LE_1LC0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_22 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_1LG0RB_---1LE_1LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_23 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_1LG0RB_---1LE_1RC0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2726_24 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1RA0LF_1LG0RB_---1LE_1RC0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
