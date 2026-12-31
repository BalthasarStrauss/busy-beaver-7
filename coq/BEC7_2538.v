(* BEC7_2538.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2538) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2538_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0LE_---1LE_1LA1RC_1RG0RF_0LC0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2538_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RF_0LE0LD_1RE0RB_0LA1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LF_0RE0RD_1LE0LB_0RA1RG_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2538_02 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_0LE0LD_1RE0RB_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_0RE0RD_1LE0LB_0RA1LF_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_03 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_1RC0LE_0RA0LD_0RA---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_1LC0RE_0LA0RD_0LA---_0RA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_04 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_1RC0LE_0RA0LD_0RA---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_1LC0RE_0LA0RD_0LA---_0RA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_05 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_1RC0LE_0RA0LD_0RA---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_1LC0RE_0LA0RD_0LA---_0RA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_06 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_1RC0LE_0RA0LD_0RA---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_1LC0RE_0LA0RD_0LA---_0RA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2538_07 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD0LE_1LG1LA_1LF---_1LD1LC_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2538_08 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1RE_0LA1LD_1RF1LA_0RG---_0LC0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_09 : ~halts (TM_from_str "1RB0RC_1RC1RG_0RD0RA_1LE0LD_1LF0LD_1RA0LC_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2538_10 : ~halts (TM_from_str "1RB0RC_1RC1RG_0RD0RA_1LE0LD_1LF1LG_1RA0LC_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_11 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RA_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LA_1RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_12 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LA_1LA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_13 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RA_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LA_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_14 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RA_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LA_1LE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_15 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RE_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LE_1RB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_16 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RE_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LE_1LA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_17 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RE_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LE_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2538_18 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LF_0RF1LE_1RB0LE_---0RE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RF_0LF1RE_1LB0RE_---0LE_1LE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_19 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LC_0LC1LE_---0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RC_0RC1RE_---0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_20 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LC_0LC1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RC_0RC1RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_21 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LC_0LC1RD_---0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RC_0RC1LD_---0LA_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_22 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LC_0LC1RD_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RC_0RC1LD_0LA0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_23 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LE_0LC1LE_---0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RE_0RC1RE_---0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2538_24 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LE_0LC1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RE_0RC1RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.
