(* BEC7_2654.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2654) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA---_0RG0LG_0RE0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA0RG_0RE0LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_02 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA0RG_0RE0LF_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_03 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA0RG_0RE0LF_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA1RG_0RE0LF_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RB_0LA1RG_0RE0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_06 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_0RE0LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_0RE0LF_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_0RE0LF_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_09 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_0RG0LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_1RB0LF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_11 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_1RB0LF_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_12 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_1RB0LF_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_13 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA0RG_1RD0LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_14 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_0RE0LF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_15 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_0RE0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_16 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RB0LF_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_17 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RB0LF_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_18 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RB0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_19 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RD0LF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_20 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RD0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_21 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RG0LF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_22 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RE_0LA1RG_1RG0LF_1RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_23 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_0RE0LF_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2654_24 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0RC_0LE0RG_0LA---_0RE0LF_0RF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
