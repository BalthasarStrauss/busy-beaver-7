(* BEC7_3043.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3043) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_00 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1RC_1LE1RA_1LF0RB_1RC0LF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD1LC_1RE1LA_1RF0LB_1LC0RF_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1RC_1LE1RA_1LF0RF_1RC0LF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_0RG0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_3043_03 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RC_1RG1LE_---1LF_1LC0LA_0LF1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_3043_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1LE0LD_1LF1LF_0RG1LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_1RE0RD_1RF1RF_0LG1RD_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_3043_05 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1LF0LE_0LF1LC_0RA0LE_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_1RF0RE_0RF1RC_0LA0RE_1RF0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G F [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3043_06 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LC_1LE1LF_0RF1LC_1RC0RA_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RC_1RE1RF_0LF1RC_1LC0LA_1LF1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3043_07 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LG_1LE1RC_0RF0LE_1LD1RA_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RG_1RE1LC_0LF0RE_1RD1LA_0LD0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3043_08 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RA_1LE1RF_1RC1LD_1RE0LE_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LA_1RE1LF_1LC1RD_1LE0RE_1LC0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3043_09 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RA_1LE1RF_1RC1LD_1RG0LE_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LA_1RE1LF_1LC1RD_1LG0RE_1LC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3043_10 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_0LD0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3043_11 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_3043_12 : ~halts (TM_from_str "1RB1RG_1RC0LA_0LD0RD_1LE0RE_0RF0LE_1LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RA_0RD0LD_1RE0LE_0LF0RE_1RC0LA_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B E [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RA_---1LE_1LF0LE_1RF0RB_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0LA_---1RE_1RF0RE_1LF0LB_1LB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_3043_14 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RC_1RG1LE_---1LF_1LC0LA_0LB1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_3043_15 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RD_1LE1RF_1LB---_1RC1RA_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LD_1RE1LF_1RB---_1LC1LA_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_3043_16 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1RD_1LE1RF_1LB---_1RC1RA_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1LD_1RE1LF_1RB---_1LC1LA_0LF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3043_17 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LC1LD_0RE0LB_0RF1RE_0LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RC1RD_0LE0RB_0LF1LE_0RB0LA_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3043_18 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RA_1LE1LE_0RF0LB_0RC1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LA_1RE1RE_0LF0RB_0LC1LF_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_19 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RE_---1LB_0RG1RF_1LG0RD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LE_---1RB_0LG1LF_1RG0LD_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_20 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RE_---1LB_0RG1RF_1RG0RD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LE_---1RB_0LG1LF_1LG0LD_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_21 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_0LD1LE_1LF1LE_1RA0LD_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3043_22 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_0LE1RD_1LF1LE_1RA0LD_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1000 *)
Lemma bec7_3043_23 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LA_1LE0RC_0LF---_1LG1LB_0LB0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;0;1;0] [1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3043_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_0LA0RF_1RA---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_0RA0LF_1LA---_1LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
