(* BEC7_2417.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2417) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LB1LD_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RB1RD_1LC0LG_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LB1LD_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RB1RD_1LC1LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LB1LD_1RG---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RB1RD_1LG---_1LD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LF1LD_0LG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RF1RD_0RG0LB_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LF1LD_0LG0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RF1RD_0RG0LF_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LF1LD_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RF1RD_1LC1LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2417_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1LC0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1RC0LB_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [1] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1LD0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1RD0LB_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1LD0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1RD0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1LF0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1RF0LB_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RC0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LC0LB_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RC0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LC0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RC0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LC0LF_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LC0LF_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LC0LG_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2417_15 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LG1LD_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RG1RD_1LG0LB_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2417_18 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RC_0LA0LA_0RF0LA_1RG0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LC_0RA0RA_0LF0RA_1LG0LC_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2417_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RC_0LA0LA_0RF0RG_1RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LC_0RA0RA_0LF0LG_1LA0LC_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2417_20 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RC_0LA0LA_0RF1RG_1RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LC_0RA0RA_0LF1LG_1LA0LC_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2417_21 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1LF_0LB---_1LB1RG_0RG1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1RF_0RB---_1RB1LG_0LG1RG_1LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E G [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2417_22 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1LF_0LB---_1LB1RG_1LG0RC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1RF_0RB---_1RB1LG_1RG0LC_1LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E G [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
