(* BEC7_2921.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2921) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2921_00 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RF_1LA0RE_---0RF_1RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LF_1RA0LE_---0LF_1LG0RA_1RA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2921_01 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RG_1LA0RE_---0RF_1RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LG_1RA0LE_---0LF_1LG0RA_1RA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] G G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2921_02 : ~halts (TM_from_str "1RB1LG_1RC1LE_0LD0RA_1LA1LD_1LB1RF_1LE0LF_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2921_06 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LE1LA_---1RF_0LD1LF_0LA1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2921_07 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RF_0LE---_0LA1LE_1RE0RF_1LD1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2921_08 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD1RA_1RE0RA_1LB0LF_1LB0LB_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2921_09 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RA_0RB0LE_1LF1LA_1LB0LC_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2921_10 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RA_1LF0LE_0RC1LA_1LB0LC_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2921_11 : ~halts (TM_from_str "1RB1LG_1RC1LF_0LD0RA_1LF0LE_1LF1LA_1LB0LC_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2921_14 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RB_1LF0LE_---1RF_0LA0RF_1LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2921_15 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1LB0LD_0RE0LA_1LD0LE_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2921_16 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RC_0LE0RG_1LB0LF_0LA1RE_---0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2921_17 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RC_0LE1LA_---1RF_0LD1LF_0LA1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2921_18 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RF_0LE---_0LA1LE_1RE0RF_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2921_19 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RC_1LA1LE_---1LF_0RA0LG_1LC0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;0;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2921_20 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RC_1LA1LE_---1LF_1LC0LG_1LC0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;0;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2921_21 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RE_0RF0LE_0LG0LD_1RA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0LE_0LF0RE_0RG0RD_1LA---_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
