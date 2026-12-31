(* BEC7_3041.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3041) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_3041_00 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD1RC_1LE1RE_0RF0LE_0RB0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD1LC_1RE1LE_0LF0RE_0LB0RA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3041_01 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF0LD_0LE0LC_1RA0RC_1RE---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF0RD_0RE0RC_1LA0LC_1LE---_0RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3041_02 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF1LD_0LE0LC_0LC1LB_0RA---_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF1RD_0RE0RC_0RC1RB_0LA---_0LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [1] [0;1] [1;1] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3041_03 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF1LD_0LE0LD_0LC1LE_0RA---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF1RD_0RE0RD_0RC1RE_0LA---_0LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_3041_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF1LD_0LE1LB_0LC---_1RA0LF_0RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_3041_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF1LD_0LE1LB_0LC---_1RA0LG_0RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_3041_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF1LD_0LE1LB_0LC---_1RA0RE_0RD0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_3041_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE1LD_0LB---_1RF0LG_0RA0RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE1RD_0RB---_1LF0RG_0LA0LF_1RC0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E C [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3041_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_1LE0LD_0LF0RE_0RB---_0LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3041_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_1LE0LD_1LF0RE_1RA---_0LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_3041_17 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD0LB_1LE---_1RF0LE_1LB1RA_1LG0RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E G [0] [1] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_3041_18 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD0LB_1RC---_1RF0LE_1LB1RA_1LG0RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E G [0] [1] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_3041_20 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RD1LB_---0RE_1RA0RB_0LB1RC_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LD1RB_---0LE_1LA0LB_0RB1LC_0LF1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E F [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_3041_21 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RD1LB_---0RE_1RA0RB_0LB1RC_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LD1RB_---0LE_1LA0LB_0RB1LC_1LF1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3041_23 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RC1RD_1LE0RB_0RF0LE_1LD1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_1LC1LD_1RE0LB_0LF0RE_1RD1LA_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_3041_24 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0RB_0RF1RC_1LD1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0LB_0LF1LC_1RD1LF_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A C [1] [0] [0;0] [0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
