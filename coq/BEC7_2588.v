(* BEC7_2588.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2588) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LD0LE_1RB0LE_0RE---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RD0RE_1LB0RE_0LE---_1LE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_01 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA---_1RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA---_1LA0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA---_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA---_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA0RD_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA0LD_1RC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA0LD_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RA1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LA1RC_1RF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE---_1RB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_09 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE---_1LA0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_10 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE---_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_11 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE---_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE0RD_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE0LD_1RC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_13 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE0LD_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2588_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE---_1RB0LE_0RE1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE---_1LB0RE_0LE1RC_1RF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_15 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE0LA_0RD0LE_0RA---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE0RA_0LD0RE_0LA---_1RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_16 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE0LA_0RD0LE_0RA---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE0RA_0LD0RE_0LA---_1LA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_17 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE0LA_0RD0LE_0RA---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE0RA_0LD0RE_0LA---_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_18 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1LC_1RB0LE_0RE---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1RC_1LB0RE_0LE---_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_19 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1RG_1RB0LE_0RA---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1LG_1LB0RE_0LA---_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_20 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1RG_1RB0LE_0RE---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1LG_1LB0RE_0LE---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_21 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LF_1LE1RG_1RB0LE_0RE---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RF_1RE1LG_1LB0RE_0LE---_1LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_22 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0RC_1LE1LB_1RF0LE_1LD1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0LC_1RE1RB_1LF0RE_1RD1RA_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2588_23 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0RC_1LE1LB_1RF0LE_1LD1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0LC_1RE1RB_1LF0RE_1RD1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2588_24 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE1RA_1RB0LE_---0RE_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE1LA_1LB0RE_---0LE_0LC1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
