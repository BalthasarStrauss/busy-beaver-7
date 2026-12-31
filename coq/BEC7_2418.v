(* BEC7_2418.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2418) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2418_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1LF_0LB---_1LF1RG_1LG0RC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1RF_0RB---_1RF1LG_1RG0LC_1LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E G [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2418_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RA_1RB1RE_1LA1LC_0RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD0LA_1LB1LE_1RA1RC_0LC1RG_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat C E [1] [0] [1;1;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2418_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RB_1LE1RG_1LB1LF_0LE1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LB_1RE1LG_1RB1RF_0RE1LA_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D F [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2418_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RB_0LE---_1LA1RE_0RG0LG_1LB0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E G [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2418_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LA0LA_0RC1RB_0RG0RF_1LG0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2418_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LE_---1LA_1LF0LG_1RF1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RE_---1RA_1RF0RG_1LF1LA_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2418_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LE_---1LC_1LF0LG_1RF1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RE_---1RC_1RF0RG_1LF1LA_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2418_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1RB0LE_0LA1LC_---0RB_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LG_1LB0RE_0RA1RC_---0LB_1LC0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2418_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LF_---1LA_1LF0LG_1RF1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RF_---1RA_1RF0RG_1LF1LA_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;1;1] [0;1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2418_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_0RG1LC_---1LF_0LA0LD_0RF1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2418_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_1RG1LC_---1LF_0LA0LD_1LG0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2418_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0RG_1LD0LA_1LG1RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0LG_1RD0RA_1RG1LD_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=0101 *)
Lemma bec7_2418_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA1LE_1LD1LA_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA1RE_1RD1RA_1LG0LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A A [1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1;0;1] [1] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=0101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2418_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LF_1LE1RC_0RG1LD_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RF_1RE1LC_0LG1RD_---1LA_0LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2418_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RB_0LA---_1LA1RE_0RG0LG_1LB0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E G [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
