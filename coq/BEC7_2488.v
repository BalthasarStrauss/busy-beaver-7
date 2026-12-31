(* BEC7_2488.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2488) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2488_00 : ~halts (TM_from_str "1RB0RA_0RC0RD_1RD0RE_1LE0RE_1LG0LF_1LD---_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2488_01 : ~halts (TM_from_str "1RB0RA_0RC0RE_0LD1LG_0LE1LD_1RF0RC_1RC---_0LA1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2488_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LB1LD_1LE1LB_1LF0LC_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1RB1RD_1RE1RB_1RF0RC_1LG0LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [0;1;1;1] (@nil Sym) [0] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2488_08 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RE_1LE0LB_1LF0LC_1RG1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0LE_1RE0RB_1RF0RC_1LG1RB_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F E [0] [1] [1;1;0;1] [1;0;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;0;1;0] [1] [0] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2488_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RE_1LE0LG_1LF0LC_1RA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0LE_1RE0RG_1RF0RC_1LA1RB_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F E [0] [1] [1;1;0;1] [1;0;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;0;1;0] [1] [0] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2488_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD0RE_1LE1LD_1LF0LC_1RG1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD0LE_1RE1RD_1RF0RC_1LG1RB_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F E [0] [1] [1;1;0;1] [1;0;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;0;1;0] [1] [0] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2488_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_1LE1RA_1RB0LE_1RG1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1LD_1RE1LA_1LB0RE_1LG1RE_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2488_20 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE0RA_1RF0LC_1LG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1LD_1RE0LA_1LF0RC_1RG0LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [1;1;1;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;1;0;0] [0;0;1;1] [1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2488_21 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RD_1LE0RA_1RF0LC_1LG0RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1LD_1RE0LA_1LF0RC_1RG0LD_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [1;1;1;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;1;0;0] [0;0;1;1] [1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=1000 *)
Lemma bec7_2488_22 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RG_0LE---_1LF0LD_1RB0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1LG_0RE---_1RF0RD_1LB0RB_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [0] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=011 *)
Lemma bec7_2488_24 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1LD_1LE0LC_0LF1LC_1RA---_0RE0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
