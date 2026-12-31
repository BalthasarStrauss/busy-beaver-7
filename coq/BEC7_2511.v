(* BEC7_2511.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2511) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2511_00 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RF_1LE---_1RB0LE_0RG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1LF_1RE---_1LB0RE_0LG1LA_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2511_01 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LG_0LE1LD_1RE1LF_0LA1RA_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2511_02 : ~halts (TM_from_str "1RB0RB_0RC0RA_1RD1RA_1RE---_0LF1LG_1RA0LG_0LE1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=011 *)
Lemma bec7_2511_03 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD0LD_1LE0LC_1LA1LC_0RA0RG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;0] [0;1;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2511_04 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1RF_1LE---_1RB0LE_1LC1RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD1LF_1RE---_1LB0RE_1RC1LA_1LB0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=110 *)
Lemma bec7_2511_05 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1RE0LC_0LF1LC_1RA1LE_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [0;1;1] [1;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2511_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0LD_0RE0RF_0LF1RC_0LB---_0LC1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [0] [0] [1;1;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2511_09 : ~halts (TM_from_str "1RB0RB_0RC1RE_1RD---_1LE0LG_1LG0RF_1LA1RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LE_1LD---_1RE0RG_1RG0LF_1RA1LF_1LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=011 *)
Lemma bec7_2511_10 : ~halts (TM_from_str "1RB0RB_0RC1RF_1RD0LD_1LE0LC_1LA1LC_0LF0RG_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;0] [0;1;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2511_11 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1RB_0LE0RF_1RF0LD_1LC---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1LB_0RE0LF_1LF0RD_1RC---_0LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2511_12 : ~halts (TM_from_str "1RB0RB_1LA1RC_0LD0RC_1RB1LE_1LF0LG_1LD1LD_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2511_13 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD0RA_1LE1LF_1RF1LG_---1RC_1RB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C B [0] [1] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2511_14 : ~halts (TM_from_str "1RB0RB_1LB1LC_0LD0LE_0RA---_1RF1LE_0RF0LG_1RD0LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2511_15 : ~halts (TM_from_str "1RB0RB_1LB1LC_1RD0LF_0RA1LE_---0LD_1RG1LF_0RG0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2511_16 : ~halts (TM_from_str "1RB0RB_1LC---_0LA0LD_0RE1RE_1LF0RE_1RD0LG_0LB1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2511_17 : ~halts (TM_from_str "1RB0RB_1LC---_0LA1LD_1RE0LG_---1RF_1LD0RF_0LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2511_18 : ~halts (TM_from_str "1RB0RB_1LC---_0LA1LD_1RE0LG_---1RF_1LD0RF_0LB1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A F [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2511_19 : ~halts (TM_from_str "1RB0RB_1LC---_0LA1LD_1RE0LG_0LB1RF_1LD0RF_0LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2511_20 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RD1LB_---0RE_1RF0RE_1RG1RD_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2511_21 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RD1LB_1RE0RD_1RF1RG_1RA1LF_---0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2511_22 : ~halts (TM_from_str "1RB0RB_1LC0LC_1LE1RD_---0RC_1RF0LE_0RG1RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RC_1RE1LD_---0LC_1LF0RE_0LG1LF_1RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2511_24 : ~halts (TM_from_str "1RB0RB_1LC0LF_1LF1RD_0LF0RE_0RD0RG_0RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_1RF1LD_0RF0LE_0LD0LG_0LC0RB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.
