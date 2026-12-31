(* BEC7_2602.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2602) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2602_01 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD1RD_1RA0LE_0RD1LC_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD1LD_1LA0RE_0LD1RC_0LG0RC_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2602_03 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LC_1RA1RB_1LF1RA_1LC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RC_1LA1LB_1RF1LA_1RC0LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2602_07 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD0LE_1LA0LE_0LG1LD_0RA0RE_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2602_08 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RD_0LA0LE_0LA0LF_0RG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD0LD_0RA0RE_0RA0RF_0LG0RE_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2602_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0LC_1LE1RA_1LC---_0RG1LA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0RC_1RE1LA_1RC---_0LG1RA_0RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2602_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RE_0LE0LF_1LA0LE_0RG1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LE_0RE0RF_1RA0RE_0LG1RD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2602_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RE_0LE1RA_1LA0LE_0RG1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LE_0RE1LA_1RA0RE_0LG1RG_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2602_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0RE_1RA1LF_1LD0LD_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0LE_1LA1RF_1RD0RD_1LF1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [1] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2602_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RB_0RA0LE_0LD1LC_1RD0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LB_0LA0RE_0RD1RC_1LD0RC_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2602_17 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LE_1LE1RC_1LF1LD_0RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RE_1RE1LC_1RF1RD_0LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2602_18 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LE_1LE1RC_1LF1LD_0RB1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RE_1RE1LC_1RF1RD_0LB1LC_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2602_19 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LE_1LE1RC_1LF1LD_0RB1RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RE_1RE1LC_1RF1RD_0LB1LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=111 *)
Lemma bec7_2602_22 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD0RE_0RB0LC_0LB1RA_0RG1LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD0LE_0LB0RC_0RB1LA_0LG1RB_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [0] [0] [1;0;1] [1;1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;1;1] [1;0;1] [1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2602_23 : ~halts (TM_from_str "1RB0RF_1RC1LG_0RD0RC_1LE---_1RA1LA_0LD0LA_1LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2602_24 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LC0LD_1LA1RE_1LC1RD_0RG0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RC0RD_1RA1LE_1RC1LD_0LG0LE_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
