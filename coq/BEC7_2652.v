(* BEC7_2652.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2652) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_1RF1LE_1LD0LE_1RG0RF_1RA1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2652_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RG_0LD1RE_0LA1RF_0RC1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LG_0RD1LE_0RA1LF_0LC1LD_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_0LE0RB_0RG0LF_0LA1LF_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_0LE0RB_1RG0LF_0LA1LF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_0LE0RG_0RE0LF_0LA1LF_1RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RA_0LE0RB_1RG0LF_0LA1LF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RA_0LE0RG_0RE0LF_0LA1LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LE0RB_0RE0LF_0LA1LF_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LE0RB_0RE0LF_0LA1LF_---1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_09 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RG_1LE1LD_0LA0RB_1RD0LE_---1RE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A F [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=0111 *)
Lemma bec7_2652_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RC_0LE1LD_0LF0LG_1LA0RC_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D C [1] [0] [0;0;0;0] [0;1;1;1] [1;1;1;1] [0;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_11 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_0LE0LD_1RE0RB_0LB1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_0RE0RD_1LE0LB_0RB1LA_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_0LE0LD_1RE0RB_0LF1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_0RE0RD_1LE0LB_0RF1LA_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_0LE0LD_1RE0RB_0LF1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_0RE0RD_1LE0LB_0RF1LA_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_14 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_0LE0LD_1RE0RB_0LG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_0RE0RD_1LE0LB_0RG1LA_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RG_0LE0LD_1RE0RB_1LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LG_0RE0RD_1LE0LB_1RD1LA_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RG_0LE0LD_1RE0RB_0LF1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LG_0RE0RD_1LE0LB_0RF1LA_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_17 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1RE---_1LF1LC_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LG_1LE---_1RF1RC_0RF0RA_1LE1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2652_18 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE1RG_0LA0LF_0RB1LE_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_19 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LC_1RE1LC_1RF0RE_1RA1RE_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2652_20 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RE_0LE---_1RF1RE_1LG1LC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD0LE_0RE---_1LF1LE_1RG1RC_0RG0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_21 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_0LG0LE_1LF1LB_1LG---_0RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2652_22 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LB0LF_---1LG_1LE1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2652_23 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1RA0LE_0RC1LF_1LD1LG_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2652_24 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1RA0LE_1RB1LF_1LD1LG_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
