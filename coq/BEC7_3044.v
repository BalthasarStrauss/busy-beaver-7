(* BEC7_3044.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3044) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3044_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LD_0LA0RF_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RD_0RA0LF_1LA---_1LD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3044_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_0RE0LD_1LC---_0LA1RA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LF_0LE0RD_1RC---_0RA1LA_1LE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3044_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_0RE0LD_1LC---_0LF1RA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LF_0LE0RD_1RC---_0RF1LA_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3044_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_1RE0LE_1LC0LD_0LA0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LF_1LE0RE_1RC0RD_0RA0LA_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_3044_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_1RE0LE_1LC0LE_0LA0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LF_1LE0RE_1RC0RE_0RA0LA_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F E [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3044_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_0RF0LE_1LB1LC_1LE0RC_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3044_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RC_0RF1LE_1LB1RB_0RA0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LC_0LF1RE_1RB1LB_0LA0RA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RB_0RF1LE_1RC0LE_0RC1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LB_0LF1RE_1LC0RE_0LC1LA_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RB_1RA1LE_1RC0LE_0RD1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LB_1LA1RE_1LC0RE_0LD1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RA1LE_1RC0LE_---1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LA1RE_1LC0RE_---1LA_1RC0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RC1LE_1RC0LE_1LC1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LC1RE_1LC0RE_1RC1LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RC1LE_1RC0LE_1RA1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LC1RE_1LC0RE_1LA1LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RF1LE_1RC0LE_0RC1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LF1RE_1LC0RE_0LC1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RF1LE_1RC0LE_1LD1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LF1RE_1LC0RE_1RD1LA_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RF1LE_1RC0LE_1RA1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LF1RE_1LC0RE_1LA1LA_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_15 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_0RG1LE_1RC0LE_---1RA_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_0LG1RE_1LC0RE_---1LA_1LA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_16 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1LA1LE_1RC0LE_1LC1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1RA1RE_1LC0RE_1RC1LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_17 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1LA1LE_1RC0LE_1RA1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1RA1RE_1LC0RE_1LA1LA_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1LF1LE_1RC0LE_0RC1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1RF1RE_1LC0RE_0LC1LA_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_19 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1RA1LE_1RC0LE_0RD1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1LA1RE_1LC0RE_0LD1LA_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_20 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1RF1LE_1RC0LE_1LC1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1LF1RE_1LC0RE_1RC1LA_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3044_21 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RF_1RG1LE_1RC0LE_---1RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LF_1LG1RE_1LC0RE_---1LA_1RC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
