(* BEC7_2419.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2419) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=011 *)
Lemma bec7_2419_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1LA0LE_1RA0LF_0RC0LD_1RE0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [0] [0] [0;1;0] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0] [0;1;1] [0;1;1] (@nil Sym) [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2419_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RC_0LA0LA_0RF0LA_1RA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LC_0RA0RA_0LF0RA_1LA0LC_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2419_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1LB0LE_1LC1RF_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_1RB0RE_1RC1LF_0RA0LB_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2419_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LD_0LF0RE_1LD1LE_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A G [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2419_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RB_---1LA_1LF0LF_0RC0LE_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LB_---1RA_1RF0RF_0LC0RE_0LB1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2419_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA1LG_1RA0LF_0LA1LD_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA1RG_1LA0RF_0RA1RD_1LC1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [0;1;1] [0;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2419_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LE1RB_1RA1LF_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RE1LB_1LA1RF_0LD0RF_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2419_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1LE1RA_1RC1LD_1RE1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1RE1LA_1LC1RD_1LE1LB_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2419_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RG_0LA1LD_1LF0RE_0LB---_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2419_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RD_1LE1RB_1RA1LF_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LD_1RE1LB_1LA1RF_0LD0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2419_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RE_1LA1RF_0RB0LF_1RD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LE_1RA1LF_0LB0RF_1LD0RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2419_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RG_0LA---_1LA1LF_1LA0LC_0RB0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2419_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RG_0LA---_1LA1LF_1LA0LC_0RB1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1101 *)
Lemma bec7_2419_20 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RC_1LA0RC_1LG1LF_1RF1LB_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [1;0;0;1] [1;1;0;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;1;0;1] [0;1;1;1] [1;1] [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2419_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RG_1LA0RF_0LA1RD_1LE1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LG_1RA0LF_0RA1LD_1RE1LF_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2419_24 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD1RG_1LA0RF_0LA1RD_1LE1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD1LG_1RA0LF_0RA1LD_1RE1LF_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
