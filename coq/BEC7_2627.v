(* BEC7_2627.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2627) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0001 *)
Lemma bec7_2627_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0LE---_1LC1LB_1RG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RF0RD_0RE---_1RC1RB_1LG0RB_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [1] [1;0;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [0;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0001 *)
Lemma bec7_2627_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0LE---_1LC1LE_1RG0LB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0RF0RD_0RE---_1RC1RE_1LG0RB_0LA1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [1] [1;0;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [0;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2627_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1RE_1RF---_0LG0RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LD0RC_0RB1LE_1LF---_0RG0LC_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2627_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD1RC_1LE1LG_0LF0LE_0RB1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LD1LC_1RE1RG_0RF0RE_0LB1LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=011 *)
Lemma bec7_2627_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_0LE0RA_1LF0LF_1RD0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_0RE0LA_1RF0RF_1LD0LC_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G F [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;0;0] [0;1;1] [0] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2627_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0RE1LD_1RF0LB_1RC0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA0RD_0LE1RD_1LF0RB_1LC0LD_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [1] [0;1;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2627_09 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LF1LD_0LE1LB_0LC---_1RA0LA_0RD0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1001 *)
Lemma bec7_2627_12 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RA0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LA0LD_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [0] [1] [1;1;0;1] [1;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=0101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2627_19 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_1RA---_0LF1LB_1RD1LB_1RE0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2627_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_1RA---_0LF1LB_1RD1RC_1RE0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2627_21 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_0RE0LB_1LD1LF_1LC---_1RC0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2627_22 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_0RE0LB_1LD1LF_1LC---_1RC0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2627_23 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_0RE0LB_1LF---_1LC0LB_1RC0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2627_24 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA0LD_0RE0LB_1LF---_1LC0LB_1RC0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
