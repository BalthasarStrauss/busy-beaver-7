(* BEC7_2920.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2920) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=1000 *)
Lemma bec7_2920_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RE_1LA0LE_1LC0LB_1RB0RB_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2920_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RB_1RA0LE_0RB1LF_0RA1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LB_1LA0RE_0LB1RF_0LA1LD_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2920_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LE_1LE1RC_0RF1LD_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RE_1RE1LC_0LF1RD_---1LA_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2920_03 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RB_---0LE_1LF0LE_0LG1LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LB_---0RE_1RF0RE_0RG1RD_1LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2920_04 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RB_---0LE_1LF0LE_1LB1LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LB_---0RE_1RF0RE_1RB1RD_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2920_05 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RB_1LE0LD_0LF1LD_1RA---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LB_1RE0RD_0RF1RD_1LA---_1LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2920_06 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD1RB_1LE0LD_1LF1LD_1RC---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD1LB_1RE0RD_1RF1RD_1LC---_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2920_08 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LG---_1LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2920_09 : ~halts (TM_from_str "1RB1LG_1RC1LA_0LD0RC_1RB1LE_1RB1LF_0LG---_1LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2920_10 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD---_1LE0RD_0LB0LF_1LA0RA_1LE0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2920_11 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD---_1LE0RD_0LB0LF_1RE0RA_1LE0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_2920_13 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD1RF_0LE0RD_1LA0RB_---1RG_1RC0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [0] [0] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;1;0;0] (@nil Sym) [0] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2920_15 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RC_0LA0LE_0LF0LB_0RA0RF_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D C [1] [0] [0;0;1;1] [1;1;1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [1;1;1;1] [1;0;1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2920_16 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RC_0LA0LE_0LF0LB_0RA1LB_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D C [1] [0] [0;0;1;1] [1;1;1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [1;1;1;1] [1;0;1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2920_21 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD1RF_---0LE_1LA0LB_1RC0RF_1LA0LE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2920_22 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD1RF_---0LE_1LA0LB_1RC0RF_1LA0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2920_23 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD1RF_---0LE_1LA0LB_1RC0RF_1LA0RE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2920_24 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0LG_1LA0RE_---0RF_1RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0RG_1RA0LE_---0LF_1LG0RA_1RA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] G G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
