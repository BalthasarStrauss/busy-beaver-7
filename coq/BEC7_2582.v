(* BEC7_2582.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2582) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2582_00 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RD1LC_1RA1LE_1LB0LE_0LD0RA_---1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2582_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB0LC_1RA---_0RG0RF_0RE1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2582_02 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RE0LD_1LB1LA_1RA0RF_0RE---_1RC0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2582_03 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF1LD_1LE1RE_1LB0LC_1RA0RF_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2582_04 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RF1LD_1LE1RE_1LB0LC_1RA0RF_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_05 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_0RG0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_0LG0LD_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_0RG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_0LG0LD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_07 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_0RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_0LG0LD_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_0RG0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_0LG0LD_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_09 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_1RG0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_1LG0LD_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_10 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LA1RD_1LE1RC_0LE0LC_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1RA1LD_1RE1LC_0RE0RC_1LG0LD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2582_11 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE1LD_0RB0RD_1LA---_0LE1LG_0LF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [0] [0] [0;0;0] [0;0;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;0;1] [1;0;0] [0;0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2582_12 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RA1RD_1LE1RG_0LE0LC_0RD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LA_1LA1LD_1RE1LG_0RE0RC_0LD1LF_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2582_13 : ~halts (TM_from_str "1RB0RF_0LC1RB_0RD1RD_1RE0LD_1LF0RG_---1LD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LB_0LD1LD_1LE0RD_1RF0LG_---1RD_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2582_14 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RA1LD_0LE1LF_1LA0RE_0LG1LC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2582_15 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RA1LD_0LE1LG_1LA0RE_0LD0RF_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2582_16 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RA1LD_0LE1LG_1LA0RE_0LD1LC_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2582_17 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1LE0RA_1LC0LG_0LE0RD_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2582_18 : ~halts (TM_from_str "1RB0RF_0LC1RD_0RF1LA_0RE---_1LB1RB_0RG0LB_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LD_0LF1RA_0LE---_1RB1LB_0LG0RB_1RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2582_19 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_1RE0RD_0LF0RA_---0LG_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2582_20 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LG_0RE0RA_---1RC_1LD0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2582_21 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1RD_1LE0LE_1RA0LD_0RG0LB_1LA0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2582_22 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_1RA0LG_1RB1LF_---0RB_1LD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2582_23 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_1RA0LG_1RB1LF_1LD0RB_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2582_24 : ~halts (TM_from_str "1RB0RF_0LC1RF_0RB1RD_1LE0LD_1RA1LC_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_0LB1LD_1RE0RD_1LA1RC_1LE1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
