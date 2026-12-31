(* BEC7_2944.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2944) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2944_00 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RE_1LE0RB_0RF0LB_1RG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LE_1RE0LB_0LF0RB_1LG---_1LC1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2944_01 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD1RE_1LE0RB_0RF0LB_1RG---_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD1LE_1RE0LB_0LF0RB_1LG---_1LC1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2944_02 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RF_1LE0RB_1RA0LB_0RG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0LF_1RE0LB_1LA0RB_0LG0RB_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2944_03 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1RF_1LE0RB_1RA0LB_0RG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1LF_1RE0LB_1LA0RB_0LG0RB_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2944_04 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1RF_1LE0RB_1RA1LC_0RG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1LF_1RE0LB_1LA1RC_0LG0RB_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10000 *)
Lemma bec7_2944_07 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD1RB_1RE1LF_1LF1RG_1LB0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LA_0LD1LB_1LE1RF_1RF1LG_1RB0RE_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E E [1] [0] [1;0;1;0;0] [1;0;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;0;0] [1;0;0;0;0] [0;1;1;0;1] [1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_08 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0RE_1LE0RB_0LG0LF_1LD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_1LD0LE_1RE0LB_0RG0RF_1RD0RE_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_09 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0RG_1LE0RB_1LC0LF_1LD0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_1LD0LG_1RE0LB_1RC0RF_1RD0RE_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_10 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0RG_1LE0RB_1LC0LF_1LD0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_1LD0LG_1RE0LB_1RC0RF_1RD0RF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_11 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1RG_1LE0RB_1LC0LF_1LD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_1LD1LG_1RE0LB_1RC0RF_1RD0RF_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2944_12 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD1RC_0LF1RE_1LF0RC_1RG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RD1LC_0RF1LE_1RF0LC_1LG0RD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2944_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_0LD0RB_0LE1LD_1RA0LG_1LE0RF_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2944_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD1RF_1LE1LD_0RA0LD_0RB0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD1LF_1RE1RD_0LA0RD_0LB0LC_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1;1;1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_15 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RB_1LC0LF_1LD0LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LB_1RC0RF_1RD0RE_1LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_16 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RB_1LC0LF_1LD0LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LB_1RC0RF_1RD0RF_1LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_17 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RB_1LG0LF_1LD0LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LB_1RG0RF_1RD0RE_1LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_18 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE0RB_1LG0LF_1LD0LF_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE0LB_1RG0RF_1RD0RF_1LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2944_20 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1RB_1LE0RC_1LB0LF_0LE1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD1LB_1RE0LC_1RB0RF_0RE1RD_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
