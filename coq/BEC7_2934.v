(* BEC7_2934.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2934) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2934_00 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RF1LD_0LE0LD_1LC0RE_---0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_1LF1RD_0RE0RD_1RC0LE_---0LG_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2934_01 : ~halts (TM_from_str "1RB1RA_1RC---_0RD0LC_1LD1LE_1RF1LF_1RA1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_0LD0RC_1RD1RE_1LF1RF_1LA1LG_1RC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_02 : ~halts (TM_from_str "1RB1RA_1RC---_0RD0RA_1LC1RE_1LF0RD_0RA0LG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_0LD0LA_1RC1LE_1RF0LD_0LA0RG_0RF0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2934_03 : ~halts (TM_from_str "1RB1RA_1RC---_0RD0RA_1RE---_1LF0RD_0RA0LG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_0LD0LA_1LE---_1RF0LD_0LA0RG_0RF0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2934_04 : ~halts (TM_from_str "1RB1RA_1RC---_0RD1LA_1LE0RG_0LF1LD_0RB0LE_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_0LD1RA_1RE0LG_0RF1RD_0LB0RE_0RB1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_06 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RA_0RD1RE_1LF0RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LA_0LD1LE_1RF0LC_0LA0RG_0RF0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=10000 *)
Lemma bec7_2934_08 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RG_1RA1LE_1LD0RF_0LE0LF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LG_1LA1RE_1RD0LF_0RE0RF_1LD0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C E [1] [1] [1;1;1;0;0] [1;0;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;0] [1;0;0;0;0] [1;1;1;0;1] [1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_09 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RB_0RA0LE_0LD1LC_0LG0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LB_0LA0RE_0RD1RC_0RG0LA_---0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_11 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RB_0RA0LE_0LG1LC_0LB0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LB_0LA0RE_0RG1RC_0RB0LA_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2934_14 : ~halts (TM_from_str "1RB1RA_1RC0RA_0RD---_1LE0LB_0RF1LF_1RD0LG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_0LD---_1RE0RB_0LF1RF_1LD0RG_1LF0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_16 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD---_1RE0LF_1LF1RD_0RG1LE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD---_1LE0RF_1RF1LD_0LG1RE_0LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2934_17 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD0LF_1LE1RC_0RG0LF_---1LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD0RF_1RE1LC_0LG0RF_---1RD_0LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_18 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD1RF_1LE0RG_1RD0LF_0RB0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD1LF_1RE0LG_1LD0RF_0LB0RE_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2934_19 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD1RG_1LE1RE_1RD0LF_0RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD1LG_1RE1LE_1LD0RF_0LB0RE_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2934_22 : ~halts (TM_from_str "1RB1RA_1RC0RD_0RD---_1LE1RF_1LF0RG_1RA0LG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LD_0LD---_1RE1LF_1RF0LG_1LA0RG_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2934_24 : ~halts (TM_from_str "1RB1RA_1RC0RD_0RD---_1LE1RF_1LF1LF_1RA0LG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LD_0LD---_1RE1LF_1RF1RF_1LA0RG_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
