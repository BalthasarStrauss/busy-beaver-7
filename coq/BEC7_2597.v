(* BEC7_2597.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2597) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_00 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_1RC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_1LC0LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_01 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_1RG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_1LG0LE_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_02 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_1RG0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_1LG0LE_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2597_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RF1LD_1LE0RA_0LC0LG_0RD0LE_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_04 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RG0LD_0RE1LB_1RA---_1RC0RE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LG0RD_0LE1RB_1LA---_1LC0LE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_05 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RG0LD_1LE1LB_0RF---_1LF0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LG0RD_1RE1RB_0LF---_1RF0LG_1LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RG0LD_1LE1LB_0RF---_1RC0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LG0RD_1RE1RB_0LF---_1LC0LG_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2597_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RG0LD_1LE1LB_1RF---_1LA0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LG0RD_1RE1RB_1LF---_1RA0LG_1LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_08 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LA0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RA0LG_---0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_09 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RA0LG_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_10 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RA0LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RA1LG_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_12 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LE0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RE0LG_---0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RE0LG_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_14 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD1RC_1LE0RA_0LB0LE_0LE1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LD1LC_1RE0LA_0RB0RE_0RE1LG_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01110 *)
Lemma bec7_2597_18 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LD0LC_1RE0LA_1LD0RC_1RA0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RD0RC_1LE0RA_1RD0LC_1LA0LG_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1;0] [0;1;1;1;0] [0;1;0;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_20 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG0LD_1LE0RD_1LA0RG_1LE0LC_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2597_21 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG0LD_1LE0RD_1LA1LE_1RE0LC_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2597_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RF0LD_1RA0LC_1RB---_1RG1RF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LF0RD_1LA0RC_1LB---_1LG1LF_1LA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2597_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RF0LD_1RE0LC_1RB---_1RG1RF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LF0RD_1LE0RC_1LB---_1LG1LF_1LA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
