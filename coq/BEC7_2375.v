(* BEC7_2375.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2375) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2375_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RD_1LE0LA_1RF0LB_---1RC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LD_1RE0RA_1LF0RB_---1LC_1LB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2375_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_1LE1LD_0LF0RC_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A G [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2375_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_1LE1LD_0LF0RD_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2375_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_1LE1LD_0LF1LE_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=1000 *)
Lemma bec7_2375_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RB_1LE0RA_1LA0LF_0LE---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0LB_1RE0LA_1RA0RF_0RE---_0LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat D F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2375_07 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LC1RD_1LA0RE_1RF---_1LG0RF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_0RC1LD_1RA0LE_1LF---_1RG0LF_1LA1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2375_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RF_1LE1LD_0LA1LG_0RB1RA_---0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [0;0;1] [0;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2375_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LG_1LA0RF_0RE0RD_0LG0RG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2375_13 : ~halts (TM_from_str "1RB0LD_0RC1RF_0LD1RA_1LE0RA_0LA1LD_1RE1RG_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [0] [1] [1;0;1] [0;0;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_2375_16 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0LA_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_2375_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1LD_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2375_19 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_1LE---_0RB0LA_1LG0RF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_1RE---_0LB0RA_1RG0LF_1LB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2375_20 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_1LE0LA_0RB0LA_1LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_1RE0RA_0LB0RA_1RD0LG_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2375_21 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RE_1LE0LA_0RB0LA_1LE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LE_1RE0RA_0LB0RA_1RE0LG_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2375_22 : ~halts (TM_from_str "1RB0LD_0RC1RG_0RD1RA_1LD1RE_1RC1LF_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_0LD1LA_1RD1LE_1LC1RF_1RB0RF_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2375_23 : ~halts (TM_from_str "1RB0LD_1LB1RC_---0RD_1RE1RG_1LF0LE_1RA1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1LC_---0LD_1LE1LG_1RF0RE_1LA1RE_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A E [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2375_24 : ~halts (TM_from_str "1RB0LD_1LB1RC_0LE0RD_1RC0RC_0LG1LF_1LA---_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
