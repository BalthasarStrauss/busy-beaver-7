(* BEC7_2631.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2631) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2631_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1LE0LE_1RA0LF_0LD1LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LA_1RE0RE_1LA0RF_0RD1RC_1LF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=001 *)
Lemma bec7_2631_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1LF1RE_0LE1LF_1RA1LD_0RC1LE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0] [0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LA1LE_1LC1LF_1LD0LG_0LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LA1LE_1LC1LF_1LD0LG_0LC1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LA1LE_1LC1LF_1LD0LG_0LF0LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_0LA1LE_1LC1LF_1LD0LG_0LF1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2631_06 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RC_1RA1LE_1LF0LB_0LA0RE_0LF1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_07 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_0LA1LE_0LG1LC_0RE0RF_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=100 *)
Lemma bec7_2631_08 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_0LE0LD_1RE0RC_0LF1RG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LF_0RE0RD_1LE0LC_0RF1LG_1LA1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C D [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2631_10 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1LE0LE_0RC1LF_1LD1RD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LA_1RE0RE_0LC1RF_1RD1LD_0LD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2631_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RB_1LF0LE_0LC0LD_1RA0LG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LB_1RF0RE_0RC0RD_1LA0RG_0LF1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=0010 *)
Lemma bec7_2631_13 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RA_1LE1RA_1LF0LE_1RC1LE_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LA_1RE1LA_1RF0RE_1LC1RE_1LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2631_14 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LF_1LE0RE_0LE1LF_1RG0LF_1LC0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2631_16 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD---_1LF0RE_1RA0LD_1LE0LF_1RD1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D A [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;0] (@nil Sym) [0] [1] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2631_18 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1RF1LE_1LB0RC_1RE1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1LF1RE_1RB0LC_1LE1LG_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2631_19 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1LA_1RE0LB_1LF1RA_---1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1RA_1LE0RB_1RF1LA_---1RG_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_20 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RA_1LE0RF_1LB---_0RE0LF_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LA_1RE0LF_1RB---_0LE0RF_0RA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2631_21 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RA_1LE0RF_1LB---_0RE1LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LA_1RE0LF_1RB---_0LE1RB_0RA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2631_22 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RA_0RB1LE_0RF0LB_0RC1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LA_0LB1RE_0LF0RB_0LC1LF_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2631_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RA_1LE1LE_0RF0LB_0RC1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LA_1RE1RE_0LF0RB_0LC1LF_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2631_24 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_0LD1LE_1LF1LE_1RA0LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
