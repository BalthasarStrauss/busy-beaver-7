(* BEC7_3138.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3138) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3138_00 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LB1RD_1RE0RC_1LF0RA_0LB1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RB1LD_1LE0LC_1RF0LA_0RB1RB_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_3138_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LE_1LE---_0RA0RB_0LD0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0RE_1RE---_0LA0LB_0RD0LA_1RC1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_3138_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1LA_1LE---_0RA0RB_0LD0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD1RA_1RE---_0LA0LB_0RD0LA_1RC1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_3138_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD1RB_0RE0LC_1LF1RA_1LD---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD1LB_0LE0RC_1RF1LA_1RD---_1RA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [0;1;0;1] [0;0;1;1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_04 : ~halts (TM_from_str "1RB0RG_0RC0RD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_3138_05 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LE_1LE1RA_1LF---_0LB0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RE_1RE1LA_1RF---_0RB0LC_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [0] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [0] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_3138_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LE_1LE1RA_1LF1LB_0LB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RE_1RE1LA_1RF1RB_0RB0LE_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [0] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [0] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_3138_07 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA0LE_1LE1RA_1LF1LF_0LB1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA0RE_1RE1LA_1RF1RF_0RB1LC_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [0] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [0] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3138_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0LF_1LE---_1LF0LE_0RF1RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD0RF_1RE---_1RF0RE_0LF1LA_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [0] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [0;1] (@nil Sym) [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3138_09 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0RF_1LE---_1LF0LE_0RF1RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD0LF_1RE---_1RF0RE_0LF1LA_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [0] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [0;1] (@nil Sym) [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3138_10 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0RF_0LE1RB_1LF1LE_1RA0LC_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [1] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=00010 *)
Lemma bec7_3138_11 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1RE_1LE0LC_0LA1RF_0RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD1LE_1RE0RC_0RA1LF_0LA0RD_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [1;0;0;1;0] [0;0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1;0] [0;0;0;1;0] [0;0;1;0;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_12 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_15 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_16 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=110 *)
Lemma bec7_3138_17 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RF_0LE1RA_1LB0LB_0RD1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD1LF_0RE1LA_1RB0RB_0LD1LB_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [0] [0] [1;0;0] [1;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [1;1;0] [1;1;0] (@nil Sym) [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_18 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3138_19 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RF_0LB0RD_1LF1RF_1RA0LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1LF_0RB0LD_1RF1LF_1LA0RB_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3138_20 : ~halts (TM_from_str "1RB0RG_0RC1RB_0LD0LC_1LE0RG_0LF1LC_1LA---_0RA1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3138_21 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1RE_1LE0LD_1RA0RF_0RG1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD1LE_1RE0RD_1LA0LF_0LG1RC_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_22 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_23 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3138_24 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
