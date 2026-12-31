(* BEC7_2350.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2350) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2350_00 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1LG1RD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1RG1LD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2350_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1RG1LD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1LG1RD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2350_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1RG1RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1LG1LD_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2350_03 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1RG1RD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1LG1LD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2350_04 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LE_0RC0RF_1LF0LC_0RG1RF_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RE_0LC0LF_1RF0RC_0LG1LF_1RB1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=001 *)
Lemma bec7_2350_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_1LE0RF_1RA1LC_1RC1RG_0RE1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [0] [1] [0;0;0] [0;0;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0] [1] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2350_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LC_1RA0RE_0RF0RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RC_1LA0LE_0LF0LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2350_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LD_0LA1RE_1LD0RF_1RC0RG_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;0;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2350_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LD_0LA1RE_1LD0RF_1RC0RG_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2350_13 : ~halts (TM_from_str "1RB0LC_1LA0LE_0RD1RF_1LE1RG_0LB1RA_0LG---_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0LD1LF_1RE1LG_0RB1LA_0RG---_0LD0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2350_14 : ~halts (TM_from_str "1RB0LC_1LA0LG_0RD0LA_1RE0RG_1RF1RC_1LA0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0LD0RA_1LE0LG_1LF1LC_1RA0LF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2350_15 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RC_0LE0RF_1RA1LF_---1LG_1LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2350_16 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RC_0LE1LD_1RA1LF_---1LG_1LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2350_17 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RC_0LE1LD_1RA1LF_---1LG_1RD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2350_18 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1LC_1RE0LD_1RF---_0LC0RG_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2350_19 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1LC_1RE0RF_1RF---_0LC0RG_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2350_20 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD0LC_1LB1RE_1RF0RE_1RC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD0RC_1RB1LE_1LF0LE_1LC0LG_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2350_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD0LC_1LB1RE_1RF0RE_1RC1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD0RC_1RB1LE_1LF0LE_1LC1LG_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2350_23 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_0LF0RE_1RF---_1RA1RG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_0RF0LE_1LF---_1LA1LG_1LC0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2350_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_0RA0RE_1RF---_1RA1RG_1RC0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [1;1;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [0;1;0] [0;1;1] [0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
