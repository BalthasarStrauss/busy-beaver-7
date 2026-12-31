(* BEC7_2348.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2348) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LD0LE_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RD0RE_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE0RA_---0LF_1RB0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE0LA_---0RF_1LB0RF_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_05 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE0RF_---0LF_1RB0LF_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE0LF_---0RF_1LB0RF_0LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_07 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD0RD_0LE0RC_0LG1LF_1LA---_1RA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2348_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RG_1LA1LF_---0LF_0LF0RA_0LE1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D B [1] [1] [1;0;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;1;0] [0;1;1] [0;1] [1] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2348_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_0LB1RF_1LA0RE_0RG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_0RB1LF_1RA0LE_0LG0RA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2348_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_0LB1RF_1LA0RE_1RG0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_0RB1LF_1RA0LE_1LG0RA_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2348_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD0RC_1LE---_0LG1LA_1LA0RF_1RD0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2348_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_0LG1LA_1LA0RF_1RD0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1LG1LA_1LA0RF_1LA0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1LG1LA_1LA0RF_1RC0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_15 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1LG1LA_1LA0RF_1RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_16 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LE_1LE---_1RG1LA_1LA0RF_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_17 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1LG1LA_1LA0RF_1LA0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_18 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1LG1LA_1LA0RF_1RC0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_19 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1LG1LA_1LA0RF_1RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2348_20 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RA---_1RG1LA_1LA0RF_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2348_21 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1RF_1LE0LD_1RA1LD_1RA0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1LF_1RE0RD_1LA1RD_1LA0LF_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2348_22 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_0LF1RC_1LA1RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_0RF1LC_1RA1LG_1LF1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2348_23 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_0LG0RF_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_0RG0LF_1LE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2348_24 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_1LA0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_1RA0LG_0RD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
