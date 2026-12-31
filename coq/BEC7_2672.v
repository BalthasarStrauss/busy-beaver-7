(* BEC7_2672.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2672) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_00 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RD0LG_---0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_01 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RD0LG_---1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_02 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RD0LG_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_03 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RD1LG_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_04 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RE0LG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_05 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RE0LG_---1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_06 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LF_0RA0RE_0RE1LG_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2672_08 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LD1LC_1RE0LB_---1RF_1LD0RF_1RA0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_09 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LC_1RA0LE_0LF1LG_---0RC_1LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_10 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LC_1RA0LE_0LF1LG_---1RA_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_11 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LC_1RA0LG_1RB1LF_1LD0RB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_12 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LE1LD_1LB---_1RD1RF_0LG0RF_0RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2672_13 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RC1RD_1LE0LF_1LA0RE_---1LG_1LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2672_14 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LD0LB_0LE1LA_1RF0RB_1RG---_1LD0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2672_15 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LD0LB_0LE1LA_1RF1LD_1RG---_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2672_16 : ~halts (TM_from_str "1RB1LC_0LC1RF_0RD0LB_1LE1RE_1LF0LG_1LA0RF_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=010 *)
Lemma bec7_2672_17 : ~halts (TM_from_str "1RB1LC_0LC1RF_1LD1LB_0LE0LB_0RA0RG_0RA0RE_1RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [0] [0] [1;1;0] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_18 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RE1LD_1LB---_0LF0RA_0LG1LF_1RD1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2672_19 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE0LD_0LB0RD_1RF1LD_0RA---_1LG1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2672_20 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RG_1LE0LB_1RF1LD_0LA1LF_0RC0RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E G [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_21 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RC_1LE1RA_1LF0LA_1LE0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LC_1RE1LA_1RF0RA_1RE0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2672_22 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RC_1LE1RA_1LF0LB_1LE0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LC_1RE1LA_1RF0RB_1RE0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2672_23 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RF_1LE1RG_0LA0LE_1RD0RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LF_1RE1LG_0RA0RE_1LD0LF_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2672_24 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RF_1LE1RG_0LA0LE_1RD0RF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LF_1RE1LG_0RA0RE_1LD0LF_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
