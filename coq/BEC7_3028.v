(* BEC7_3028.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3028) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_3028_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_0RD1LB_1RA0LF_1LE0LF_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3028_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RC0LD_0LE1LD_1RF1LE_1RA0RC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3028_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RC0LD_0LE1LD_1RF1LE_1RA0RC_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_3028_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LF0RD_1LE---_0LC0RC_1RA0LB_0LB1RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C A [0] [1] [0;1;1] [0;1;0] [0;1;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_3028_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA1LD_1LE0LC_0RD0LA_1RB1RC_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3028_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_1LE0LD_1LA0RB_1RE1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LF0RD_1RE0RD_1RA0LB_1LE1LA_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3028_10 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_1LE0LD_1LA0RB_1RE1RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LF0RD_1RE0RD_1RA0LB_1LE1LA_---1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3028_11 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0LD_1LE1RB_1LA0RB_1RE1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LF0RD_1RE1LB_1RA0LB_1LE1LA_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_12 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RA1LD_1LE1LF_0LB---_0LC1LD_1RF0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_13 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RA1LD_1LE1LF_0LB---_0LC1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_14 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RA1LD_1LE1LF_0LB---_0LC1RC_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_15 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RA1LD_1LE1RF_0LB---_0LC1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_17 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RE0LD_1LE0LD_1LF0RE_1RA---_0LB0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_18 : ~halts (TM_from_str "1RB1RG_0LC1LB_0RE0LD_1LE1RB_1LF0RE_1RA---_0LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_3028_19 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RE1LA_1LA0LB_0RC0RF_1RA0RE_---1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D E [1] [0] [0;0;0;0] [0;1;0;1] [0;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_20 : ~halts (TM_from_str "1RB1RG_0LC1RB_0RD1RC_1LE0RA_1LF1LB_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LB_0LD1LC_1RE0LA_1RF1RB_0LB0RF_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_21 : ~halts (TM_from_str "1RB1RG_0LC1RB_0RD1RC_1LE0RA_1LF1RB_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LB_0LD1LC_1RE0LA_1RF1LB_0LB0RF_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_3028_22 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LA1LD_1LE0RB_1LF0LB_1RB1LD_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3028_23 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LA1LD_1LE0RB_1LF0LB_1RD1LD_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3028_24 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0LC0RE_0LF0RE_0RC---_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
