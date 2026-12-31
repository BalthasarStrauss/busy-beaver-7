(* BEC7_2655.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2655) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_0RG0LF_0LA0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_0RG0LG_0RE0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_02 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_1LC0LG_0RE0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_03 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_1RB0LF_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_1RG0LF_0LG0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_1RG0LF_1RC0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_06 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA0RC_1RB0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA0RE_0RE0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA0RE_1RB0LF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_09 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA0RE_1RD0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA1RB_0RE0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_11 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA1RB_1RB0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_12 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA1RB_1RD0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_13 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE1RE_0LA0LG_0RE0LF_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_14 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_0LE0RG_0LA0RC_0RE0LF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_15 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_0LE0RG_0LA0RC_1RB0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_16 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_0LE0RG_0LA0RE_0RE0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_17 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_0LE0RG_0LA0RE_1RB0LF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2655_18 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RE_0LE0RG_0LA0RE_1RD0LF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2655_19 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LC0LD_0LA1RE_0RB0RG_1RD0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_1RC0RD_0RA1LE_0LB0LG_1LD0LC_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2655_21 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LC1LD_1LG0RE_1LE0RB_1RE0LA_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A C [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2655_22 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LC1LD_1LG0RE_1RE0RB_1RE0LA_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A C [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2655_23 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RC_0LE1LA_---1LF_1LG0LA_0LD0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2655_24 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RC_0LE1LG_---1RF_0LD0LA_1LF1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
