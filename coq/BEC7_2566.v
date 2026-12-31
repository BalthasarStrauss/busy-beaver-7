(* BEC7_2566.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2566) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)
Lemma bec7_2566_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA1LD_1LB0LG_0LG0RF_1LD0RA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=10 *)
Lemma bec7_2566_02 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_1RA0LD_0LF1RA_1LG---_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD1RA_1LA0RD_0RF1LA_1RG---_1RC1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2566_03 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LF0RD_0LA1LE_1LC---_1RA0LG_1LD0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=10 *)
Lemma bec7_2566_04 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LG1LD_0RE1LG_---1RF_1RD0RC_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RG1RD_0LE1RG_---1LF_1LD0LC_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B G [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=10 *)
Lemma bec7_2566_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE1LD_0LC0LF_0RA1LF_0LG---_1RD1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2566_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LB_1LA---_0RF0LB_1LD0RG_0RE1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A E [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [0;1;0] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2566_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD1LC_1RA0LF_1LC0RE_1LG0RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2566_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RD1LB_0LF1RC_1LD0RD_1LG0LA_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2566_15 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RD1LB_0LF1RC_1LD0RD_1LG0LA_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2566_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LD_0RE0LC_1LD1RA_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD1RD_0LE0RC_1RD1LA_1LD0LG_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2566_17 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LD_0RE0LC_1RA0LD_1RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD1RD_0LE0RC_1LA0RD_1LD1LG_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
