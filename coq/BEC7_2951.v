(* BEC7_2951.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2951) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2951_01 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LF0RD_1LG0RE_1RC1RF_1RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_1RF0LD_1RG0LE_1LC1LF_1LD0RB_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2951_02 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0LD_1LA1LD_1LB1RF_0RG---_0RG1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2951_03 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LD_0LC0RE_0RA0LF_0LG---_0LE1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2951_04 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LD_0LC0RE_0RA0LF_0LG---_0LE1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2951_06 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD0LC_1RE0RG_1RA0RF_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_1RD0RC_1LE0LG_1LA0LF_1LD---_0LF0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2951_11 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_0LC0RB_0LG0RF_0RA---_0LF1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2951_12 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RD1LB_1RG0RE_1LD1LF_0RD0LC_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2951_14 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD0RA_1LE0RG_1LB0LF_0LE---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_0LD0LA_1RE0LG_1RB0RF_0RE---_1LC1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2951_16 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RC_1RA1LE_0RG1LA_---1LG_1LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2951_18 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LF0RD_1LG0RE_1RC1RF_1RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RF0LD_1RG0LE_1LC1LF_1LD0RB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2951_19 : ~halts (TM_from_str "1RB1RC_1LC0LG_1LD0RC_1RA0LE_0RA1LF_1LB0LF_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2951_20 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1LE_1LE---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1RE_1RE---_0RE0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [1] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2951_21 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1LE_1LE---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1RE_1RE---_0RE0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [1] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2951_22 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RF0RE_0RA1LE_1LE---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LF0LE_0LA1RE_1RE---_0RE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [1] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2951_24 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1RA0LE_1LD0LD_0RF0RG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.
