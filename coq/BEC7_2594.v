(* BEC7_2594.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2594) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1LB1RG_1RB0RA_0LE---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_1RB1LG_1LB0LA_0RE---_0RC0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2594_04 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1RD_0LF0LB_---1RF_0RG1RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE1LD_0RF0RB_---1LF_0LG1LA_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2594_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1RD_1LA0LB_---1RF_0RG1RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE1LD_1RA0RB_---1LF_0LG1LA_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_06 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RG0LD_1LE0LC_1RA0LC_1RE0RA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0101 *)
Lemma bec7_2594_09 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RC0LD_0LE1RA_1LB1LD_0RD1RG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [1] [1] [0;0;1;1] [0;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1] [1] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1010 *)
Lemma bec7_2594_10 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE0LD_0LE1RA_1LB1LD_0RD1RG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [0] [0] [0;1;1;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RF0LD_1RA0LC_---1RF_0RG1RA_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LF0RD_1LA0RC_---1LF_0LG1LA_1RA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LC_0RE1LC_---1RF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RC_0LE1RC_---1LF_1LG0RE_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2594_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1RE1LD_1RA0LC_0RG0RB_0LG1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_16 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE0LD_0LC1LB_1RA---_0LE0RA_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE0RD_0RC1RB_1LA---_0RE0LA_1LB1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_17 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE0LD_0LC1LB_1RA---_0LE0RA_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE0RD_0RC1RB_1LA---_0RE0LA_1LF0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_20 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0LB_1LB0LB_1RC0RF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_21 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0LB_1LB0LD_1RC0RA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_22 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0LB_1LB0LD_1RC0RF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_23 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0LB_1LB1LB_1RC0RA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2594_24 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_0RE0LB_1LB1LB_1RC0RF_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
