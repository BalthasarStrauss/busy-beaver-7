(* BEC7_2653.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2653) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2653_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1RC0LE_1RB0LF_1LC1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2653_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1RC0LE_1RD0LF_1LC1LG_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RC_0RE0LA_1LF1RD_0LG0LD_---1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2653_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RC_0RE0LA_1RF1RD_1LG0LB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2653_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RC_0RE0LA_1RF1RD_1LG1LD_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2653_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RC_0RE0LA_1RF1RD_1LG0LE_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2653_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RC_0RE0LA_1RF1RD_1LG0RB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2653_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RE_1LD0LA_0RF0RC_1LG1RG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2653_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_0RE0LA_0LF---_0RG0RC_1LE1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2653_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1LE0LA_0LF0LD_0RC1LG_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A F [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_10 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0RC_1LE0RG_0RF0LE_0LA0LF_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2653_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_---0LA_1LB0LE_0RG0RC_1LA0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2653_12 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_---0LA_1LB0LE_1RG0RC_1LE1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2653_13 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RF_1LA0LA_1LB0LE_0RD0RG_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_15 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_0LB0RB_1LF0LA_0LG0LD_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_16 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_0LB0RB_1LF0LA_0LG0LD_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_17 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_0LB0RB_1LF0LA_1LG0LD_---0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_18 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RC_0LB0RB_1LF0LA_1LG0LD_---1RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_19 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD---_0LE0RG_0LA0RE_1RG0LF_1RE0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_20 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD---_0LE0RG_0LA0RE_1RG0LF_1RE1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_22 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RB_0LE0RG_0LA0RC_0RE0LF_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_23 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0LG_0LA---_0RE0LF_0RG0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2653_24 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0LG_0LA---_1RB0LF_0RG0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
