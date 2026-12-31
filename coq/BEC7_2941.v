(* BEC7_2941.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2941) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2941_00 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_1LB0LD_1LG0RF_1RB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1LE0RD_1RB0RD_1RG0LF_1LB1LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2941_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1LC_0LE0LG_1LF---_0LG1RA_1RE1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2941_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1LC_0LE0LG_1LF---_1LG1RA_1RA1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2941_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LF1LD_0LE---_1LC1LB_1RG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RF1RD_0RE---_1RC1RB_1LG0RB_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2941_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LF1LD_0LE---_1LC1LE_1RG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RF1RD_0RE---_1RC1RE_1LG0RB_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2941_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RD1RC_1LE1RA_1LE0LF_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0LD1LC_1RE1LA_1RE0RF_1LC0RF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2941_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RF0LD_1LE1RE_1RC0LE_1LD1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0LF0RD_1RE1LE_1LC0RE_1RD1LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2941_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0RD_1RA1LB_0LF0LD_1LG---_1LD1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2941_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0RD_1RF1LB_0LF0LD_1LG---_0LD1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2941_13 : ~halts (TM_from_str "1RB1RB_1LC1LD_1RC0LB_0LE0RB_1RF0LD_0RF1RG_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2941_14 : ~halts (TM_from_str "1RB1RB_1LC1LG_1LD0RD_1RE0LD_1RF---_0RB1RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_1RD0LD_1LE0RD_1LF---_0LB1LA_1RG0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2941_15 : ~halts (TM_from_str "1RB1RB_1LC1RA_1RG1LD_1LE0RF_1RB0LE_0LC1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LA_1LG1RD_1RE0LF_1LB0RE_0RC1LC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2941_16 : ~halts (TM_from_str "1RB1RB_1LC1RA_1RG1LD_1LE0RF_1RB0LE_0LF1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LA_1LG1RD_1RE0LF_1LB0RE_0RF1LC_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2941_17 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RA0RF_0RG0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LA0LF_0LG0LE_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2941_18 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RA0RF_1RG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LA0LF_1LG0LE_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2941_19 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RA0RF_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LA0LF_1LG0LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2941_20 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RG0RF_0LC0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LG0LF_0RC0LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2941_21 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RG0RF_1LC0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LG0LF_1RC0LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2941_22 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LD_1RG0RF_1RE0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_0LB1RD_1RC0RD_1LG0LF_1LE0LE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2941_23 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RC0LD_1LE1RD_0RB0LE_1RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LC0RD_1RE1LD_0LB0RE_1LA0LG_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F E [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2941_24 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RD1RC_1LE0RA_0LB0LE_1LE0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LD1LC_1RE0LA_0RB0RE_1RE0LG_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
