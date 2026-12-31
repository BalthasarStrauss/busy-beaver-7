(* BEC7_2361.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2361) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_0RF1RG_---1RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_0LF1LG_---1LG_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_0RF1RG_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_0LF1LG_---1LG_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1LF1RG_0RD---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1RF1LG_0LD---_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1LF1RG_0RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1RF1LG_0LD---_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1LF1RG_0RG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1RF1LG_0LG---_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_05 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1LF1RG_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1RF1LG_0LG---_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_06 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1RF1RG_---1LD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1LF1LG_---1RD_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1RF1RG_---1LD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1LF1LG_---1RD_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1RF1RG_---1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1LF1LG_---1RG_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RE_1RF1RG_---1LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LE_1LF1LG_---1RG_1LB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0LF---_0RF1RG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0RF---_0LF1LG_0RB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0LF---_0RF1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0RF---_0LF1LG_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_12 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF---_0RA1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF---_0LA1LG_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_13 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF---_0RB1RG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF---_0LB1LG_0RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF---_0RB1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF---_0LB1LG_1LB0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_15 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF0LF_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF0RF_0LG1LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_16 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF0LG_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF0RG_1LG1LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_17 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1LE_---1RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1RE_---1LG_0RB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_18 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1LE_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1RE_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_19 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1RB_0RG1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1LB_0LG1LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_20 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1RB_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1LB_1LG1LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_21 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1RG_---1RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1LG_---1LG_0RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_22 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE0RF_0RF1RG_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE0LF_0LF1LG_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_23 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE1LF_1LF1RG_0RG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE1RF_1RF1LG_0LG---_0RB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2361_24 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1LE1LF_1LF1RG_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1RE1RF_1RF1LG_0LG---_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
