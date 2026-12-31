(* BEC7_2656.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2656) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RC_0LE1LG_---1RF_0LD0LA_1LF1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2656_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RD_0LE0RC_1LG0LA_1RB0LF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2656_02 : ~halts (TM_from_str "1RB1LA_1RC1LG_0LD0RC_0RB1LE_0LB1RF_---0LA_0LF0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_03 : ~halts (TM_from_str "1RB1LA_1RC1LG_0LD0RC_1RB1LE_1LG1LF_0LG---_1RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_04 : ~halts (TM_from_str "1RB1LA_1RC1LG_0LD1RE_---0LE_1RF1LF_0LA0RC_0RF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_05 : ~halts (TM_from_str "1RB1LA_1RC1LG_0LD1RE_---0LE_1RF1LF_0LA0RC_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2656_07 : ~halts (TM_from_str "1RB1LA_1RC1LG_0RD0RC_0LE0RE_0LF---_0RA0LA_1RB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2656_08 : ~halts (TM_from_str "1RB1LA_1RC1LG_0RD0RC_0LE0RE_0LF---_0RG0LA_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_09 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1LA_---1LF_1LG1LA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_10 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1LA_---1LF_1LG1RA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_11 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1LA_---1LF_1LG1RD_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_12 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1LF_---1LF_1LG1LA_0LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_13 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1LF_---1LF_1LG1RA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_14 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1RA_---1LF_1LG1LA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_15 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1RA_---1LF_1LG1RA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_16 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1RD_---1LF_1LG1LA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2656_17 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RC_0LE1RD_---1LF_1LG1RA_0LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2656_18 : ~halts (TM_from_str "1RB1LA_1RC1RC_0LA0RD_1RE0LF_1RB0RG_1LD0LD_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2656_19 : ~halts (TM_from_str "1RB1LA_1RC1RE_0LD0RG_1RA0LA_0RD1LF_1LB0LF_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2656_20 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LC1LD_1LG0RB_0LD1LF_---0LA_0LF1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2656_24 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RG_1RE0LD_1LF0RE_0RA0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LG_1LE0RD_1RF0LE_0LA0RF_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
