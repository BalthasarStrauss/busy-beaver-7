(* BEC7_2634.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2634) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2634_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD1LF_1LE1RA_1LF0LE_0LB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD1RF_1RE1LA_1RF0RE_0RB0LE_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD1LB_1LE1RC_0RF0LE_1LD1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD1RB_1RE1LC_0LF0RE_1RD1LA_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2634_02 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD1RF_1LE1RA_1LC---_1LA0LF_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD1LF_1RE1LA_1RC---_1RA0RF_0LE1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2634_04 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD---_1LA1LD_0RF1LA_0LB1RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD---_1RA1RD_0LF1RA_0RB1LA_1RD0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2634_05 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD---_1LA1LD_0RF1LA_1LC1RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD---_1RA1RD_0LF1RA_1RC1LA_1RD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2634_06 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD---_1LA1LD_0RF1LA_1LG1RA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD---_1RA1RD_0LF1RA_1RG1LA_1RD0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RB_1RF0LE_0LD1LC_1RC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LB_1LF0RE_0RD1RC_1LC0LA_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2634_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1LF_0LA0LE_1RA0LC_1RA0RF_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2634_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0LB_1LE---_1LF0LE_0RF1RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD0RB_1RE---_1RF0RE_0LF1LA_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [0] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [0;1] (@nil Sym) [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2634_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_1LA0RE_1RA1LC_1RG1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_1RA0LE_1LA1RC_1LG1RA_1RD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2634_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RA1RE_---0RF_1LG1RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RC_1LA1LE_---0LF_1RG1LA_1RC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_16 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1LE0LD_1RB1LD_1RC1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RF_1RE0RD_1LB1RD_1LC1LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_18 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RF_1LA0LE_1LC0LE_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LF_1RA0RE_1RC0RE_0RA0LA_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_19 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RF_1LB0LE_1LC0LE_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LF_1RB0RE_1RC0RE_0RA0LA_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2634_20 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RB_1LE0LD_1LB1LD_1RA1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LB_1RE0RD_1RB1RD_1LA1LB_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2634_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RB_1LE0LD_1RB1LD_1RC1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LB_1RE0RD_1LB1RD_1LC1LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2634_22 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_1RB1LC_1RA0LD_1RD1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LE_1LB1RC_1LA0RD_1LD1LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2634_23 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RE_1RB1LC_1RD0LD_1RA1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LE_1LB1RC_1LD0RD_1LA1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2634_24 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RG_0LE0LD_1RE0RB_1LD1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LG_0RE0RD_1LE0LB_1RD1RA_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
