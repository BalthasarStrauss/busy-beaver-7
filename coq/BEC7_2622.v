(* BEC7_2622.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2622) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1LB1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1RB1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1LD1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1RD1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1LA0RB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1LA0RB_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1LA0RD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_05 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE1RF_1RB0LE_1RA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE1LF_1LB0RE_1LA0RD_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2622_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RF_1LE0LD_0LA0LD_0RB1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LF_1RE0RD_0RA0RD_0LB1LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2622_08 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD1RC_0RE0LC_1LF1RA_1LD---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD1LC_0LE0RC_1RF1LA_1RD---_0LA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;0;1;1] [1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2622_15 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0RA_1LE0LB_1RF0RA_---1RC_0RE0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C G [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;1;1] [0;1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2622_16 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0RA_1LE0LB_1RF0RA_---1RE_0RE0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C G [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;1;1] [0;1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2622_18 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LG_1LE0LB_1RF0RA_---1RE_0RE0LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2622_19 : ~halts (TM_from_str "1RB0RG_1LC---_0LC0LD_1LE1RG_1RF0RA_1RG1RE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RC0RD_1RE1LG_1LF0LA_1LG1LE_1RC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2622_24 : ~halts (TM_from_str "1RB0RG_1LC---_0LE1RD_0RF0RC_0RD0LC_1LB1RA_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RE1LD_0LF0LC_0LD0RC_1RB1LA_0LA1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;0] [1;1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
