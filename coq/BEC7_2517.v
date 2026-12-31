(* BEC7_2517.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2517) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_00 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_0RE0RE_1RF0RC_1RG1RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_0LE0LE_1LF0LC_1LG1LD_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_01 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_0RG0RE_1RF---_1RG1RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_0LG0LE_1LF---_1LG1LD_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_02 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1LF0RE_1RF0RC_1RG1RD_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_1RF0LE_1LF0LC_1LG1LD_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_03 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LA1LA_0RG0RE_1RF---_1RG1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_0RA1RA_0LG0LE_1LF---_1LG1LD_1LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_04 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LB1LA_0RG0RE_1RF---_1RG1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_0RB1RA_0LG0LE_1LF---_1LG1LD_1LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_05 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RC1LA_0RG0RE_1RF---_1RG1RD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_1LC1RA_0LG0LE_1LF---_1LG1LD_1LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2517_06 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_0LE---_1RG0LF_1RA1RE_1LE0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_07 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_0RG0RE_1LB1RF_1RG1RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_0LG0LE_1RB1LF_1LG1LD_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_08 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RA0RE_0LB1RF_1RD1RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LA0LE_0RB1LF_1LD1LG_0LD0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_09 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RA0RE_0LB1RF_1RD1RG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LA0LE_0RB1LF_1LD1LG_0LD1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_10 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RA0RE_1LB1RF_1RD1RG_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LA0LE_1RB1LF_1LD1LG_0LD0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_11 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RA0RE_1LB1RF_1RD1RG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LA0LE_1RB1LF_1LD1LG_0LD1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_12 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_0LA0RE_---1RF_1RG1RC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_0RA0LE_---1LF_1LG1LC_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_13 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_0RF0RE_---1RF_1RG1RC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_0LF0LE_---1LF_1LG1LC_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_14 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_1LA0RE_---1RF_1RG1RC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_1RA0LE_---1LF_1LG1LC_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_15 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_1RA0RE_0RG1RF_1RD1RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_1LA0LE_0LG1LF_1LD1LC_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_16 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_1RA0RE_1RG1RF_1RD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_1LA0LE_1LG1LF_1LD1LC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_17 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_1RF0RE_---0LC_1RG1RC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_1LF0LE_---0RC_1LG1LC_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2517_18 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RF_1LE1RF_0RA0LB_0RD1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LF_1RE1LF_0LA0RB_0LD1RG_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2517_19 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RF_1LE1RG_0RA0LB_0RD---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LF_1RE1LG_0LA0RB_0LD---_0LD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1101 *)
Lemma bec7_2517_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RB_1LA0RF_1RA1RD_0RG---_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1LB_1RA0LF_1LA1LD_0LG---_1LG1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [0] [1;0;0;1] [1;1;0;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;1;0;1] [1;0;0;1] [1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2517_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE1LD_0LB1LE_---0RA_1RG0RD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LE1RD_0RB1RE_---0LA_1LG0LD_1LA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0LC_1LE1RF_1LC1RA_0LE1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0RC_1RE1LF_1RC1LA_0RE1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2517_23 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0LC_1LE1RF_1LC1RA_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0RC_1RE1LF_1RC1LA_1LB1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1101 *)
Lemma bec7_2517_24 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RA1RD_1LA0RF_0LD1RB_0RG---_1RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1LA1LD_1RA0LF_0RD1LB_0LG---_1LG1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [0] [1;0;0;1] [1;1;0;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;1;0;1] [1;0;0;1] [1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
