(* BEC7_3054.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3054) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3054_00 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RA_1RE0LF_1RC0LG_0RB1LB_1LE0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_3054_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RA_0LE0LC_0RG0RF_1LD1RF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LA_0RE0RC_0LG0LF_1RD1LF_1LG0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_3054_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RA_0LE0LC_0RG0RF_1LD1RF_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LA_0RE0RC_0LG0LF_1RD1LF_1LG1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RB_1LE0RF_0LF1LB_0LG0LA_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3054_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE1RB_1RE0LD_1LE1RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE1LB_1LE0RD_1RE1LG_1LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_3054_05 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RB_0LE1LD_1RE1RF_0LG0RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LB_0RE1RD_1LE1LF_0RG0LG_0LB0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=010 *)
Lemma bec7_3054_06 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LE_1RE0RA_1LC0LF_0LC0LG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RE_1LE0LA_1RC0RF_0RC0RG_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat D F [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [0;1;1] [0;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3054_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RG_1RE0LF_1RA0LF_0LE1RC_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LG_1LE0RF_1LA0RF_0RE1LC_1RF1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_08 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RF_1LE1RD_0LF1RG_1RA0LE_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LF_1RE1LD_0RF1LG_1LA0RE_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_09 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RF_1LE1RG_0LF1RC_1RA0LE_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LF_1RE1LG_0RF1LC_1LA0RE_1RF1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_3054_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_0LE1RB_0LF0LD_1RC0RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_0RE1LB_0RF0RD_1LC0LF_0RA0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=101 *)
Lemma bec7_3054_11 : ~halts (TM_from_str "1RB---_0RC1RF_1LC1LD_1LE1LD_0RB1LA_0RE0LG_1LB1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F F [1] [1] [0;0;1] [1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1] [1;0;1] [0;0;1] [1] [1] [1] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=000001 *)
Lemma bec7_3054_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RE_0LE0LG_1RA0LC_1RC1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LE_0RE0RG_1LA0RC_1LC1LE_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E D [0] [1] [1;0;0;0;0;1] [0;0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0;0;1] [0;0;0;0;0;1] [1;1;1;1;0;0] (@nil Sym) [0] [1] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3054_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RF_0LE1RB_1RE0LD_1LE1RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LF_0RE1LB_1LE0RD_1RE1LG_1LA1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_3054_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RG_0LE1LC_1RA0LD_0RC0RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LG_0RE1RC_1LA0RD_0LC0LE_0RA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3054_15 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RC_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3054_16 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LC_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RC_1RF0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3054_17 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RG_0LD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3054_18 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1RC_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3054_19 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1LD_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_20 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LA_1LE1RD_0LF0LG_1RA0LG_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RA_1RE1LD_0RF0RG_1LA0RG_0RF1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_21 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LA_1LE1RD_0LF0LG_1RA0LG_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RA_1RE1LD_0RF0RG_1LA0RG_0RF1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_22 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RE0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_23 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3054_24 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
