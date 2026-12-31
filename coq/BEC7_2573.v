(* BEC7_2573.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2573) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1LF1RA_0RD---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1RF1LA_0LD---_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1LF1RA_0RD---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1RF1LA_0LD---_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1RF1RA_---1LA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1LF1LA_---1RA_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1RF1RA_---1LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1LF1LA_---1RA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1RF1RA_---1LD_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1LF1LA_---1RD_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RE_1RF1RA_---1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LE_1LF1LA_---1RD_1LB0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RF_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LF_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RF_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LF_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RF_0RF1RA_---1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LF_0LF1LA_---1LA_0RE0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RF_0RF1RA_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LF_0LF1LA_---1LA_0RF0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0RF_0RF1RA_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0LF_0LF1LA_---1LA_1LB0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE1LF_1LF1RA_0RA---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE1RF_1RF1LA_0LA---_0RE0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE1LF_1LF1RA_0RA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE1RF_1RF1LA_0LA---_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE1RF_1RF1RA_---1LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE1LF_1LF1LA_---1RA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RE_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LE_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_15 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RE_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LE_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RF_---1RD_0RA1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LF_---1LD_0LA1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RF_---1RD_0RG1RD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LF_---1LD_0LG1LD_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RF_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LF_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_19 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0RF_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LA0LF_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_20 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RD0RE_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LD0LE_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_21 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RD0RE_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LD0LE_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RE0RE_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LE0LE_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RE0RE_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LE0LE_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2573_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RE0RF_0RF1LE_---1RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LE0LF_0LF1RE_---1LA_0RF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
