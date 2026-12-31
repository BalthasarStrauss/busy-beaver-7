(* BEC7_2527.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2527) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2527_00 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD1RG_1LE1RE_1LF0RG_0LB---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD1LG_1RE1LE_1RF0LG_0RB---_0LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;0] [1;1] [0] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2527_01 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RA_0LE0LA_1RC0LE_1LG0LF_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2527_02 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RA_0LE0LA_1RC0LE_1LG1RG_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_03 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1RE_1LE---_1RA1RF_0RA1LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1LE_1RE---_1LA1LF_0LA1RG_1RB1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_04 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1RG_1LE---_1LB1RB_0RA1LE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1LG_1RE---_1RB1LB_0LA1RE_1LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2527_05 : ~halts (TM_from_str "1RB0RC_0RC1LB_0RD1RC_1LE0RA_1LF---_0LG0LF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RB_0LD1LC_1RE0LA_1RF---_0RG0RF_1RC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2527_06 : ~halts (TM_from_str "1RB0RC_0RC1LC_0RD1RC_1LE0RA_1LF---_0LG0LF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_0LD1LC_1RE0LA_1RF---_0RG0RF_1RC1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_09 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RF_0LB0RG_1LF1RF_1RA0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LF_0RB0LG_1RF1LF_1LA0RB_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_10 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RF_1LE0RG_1LF1RF_1RA0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LF_1RE0LG_1RF1LF_1LA0RB_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_11 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RG_0LB0RA_1LF1RF_1RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LG_0RB0LA_1RF1LF_1LA0RB_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_15 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RG_1LE0RA_1LF1RF_1RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LG_1RE0LA_1RF1LF_1LA0RB_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_16 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RG_1LE0RA_1LF1RF_1RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LG_1RE0LA_1RF1LF_1LA0RB_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2527_18 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD1RE_1LC0RG_1RA0LB_1LE1RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD1LE_1RC0LG_1LA0RB_1RE1LE_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10 *)
Lemma bec7_2527_19 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RA_1LE0LG_0LA0LF_1LC1RD_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2527_20 : ~halts (TM_from_str "1RB0RC_0RC1RC_0RD1RC_1LE0RA_1LF---_0LG0LF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LC_0LD1LC_1RE0LA_1RF---_0RG0RF_1RC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2527_21 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_1LE---_1LB0LF_0LG0LF_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0LA_1RE---_1RB0RF_0RG0RF_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2527_22 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD1RC_0LE0RA_0LE1LF_1RB1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD1LC_0RE0LA_0RE1RF_1LB1LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2527_23 : ~halts (TM_from_str "1RB0RC_1LA---_1RD1LC_1LF1RE_1RC0RA_0LG0LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LD1RC_1RF1LE_1LC0LA_0RG0RF_1RE0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
