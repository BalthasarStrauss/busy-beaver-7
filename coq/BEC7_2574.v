(* BEC7_2574.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2574) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2574_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RE0RF_0RF1LE_---1RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1LE0LF_0LF1RE_---1LA_1LB0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2574_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB1RD_0LB0RE_1LF1RE_0LF0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB1LD_0RB0LE_1RF1LE_0RF0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2574_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RC1RD_0LB0RE_1LF1RE_0LF0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LC1LD_0RB0LE_1RF1LE_0RF0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2574_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LB_1RF0RA_1LC0RF_1LD1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RB_1LF0LA_1RC0LF_1RD1LE_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2574_04 : ~halts (TM_from_str "1RB0RE_1RC---_0LC0LD_1LF1RE_1LC1RD_1RG0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RC0RD_1RF1LE_1RC1LD_1LG0LA_1RE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2574_05 : ~halts (TM_from_str "1RB0RE_1RC---_0LC0LD_1LF1RE_1LC1RD_1RG0RA_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RC0RD_1RF1LE_1RC1LD_1LG0LA_1LE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2574_07 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RE_0LG1LC_0RF0LF_1RA0LD_1RE1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F E [1] [0] [1;0;0] [1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [1;0;1] [0;0;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2574_08 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RC_0LE1RA_0LF1LC_0LA1RG_1LF1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2574_09 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RC_0LE1RA_0LF1RA_0LA1RG_1LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_10 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RF_0LE0RE_0LF1RB_0LA1LG_0RC1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_11 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_0LE0RE_0LF1RB_0LA1LF_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_12 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_0LE0RE_0LF1RB_0LA1LF_0RE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_13 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_0LE0RE_0LF1RB_0LA1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_14 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RD_0LE1LG_0LF0LG_0LA1LF_0RA0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2574_15 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RD_0LE1LG_0LF1RB_0LA1LF_0RA0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2574_16 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RG_1LD0LE_0LF0RE_0LA0RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LG_1RD0RE_0RF0LE_0RA0LA_0LF0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2574_17 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RG_1LD0LE_0LF0RE_0LA0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LG_1RD0RE_0RF0LE_0RA0LA_1RC0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2574_18 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RG_1LD0LE_0LF1RF_0LA0RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LG_1RD0RE_0RF1LF_0RA0LA_0LF0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2574_19 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1RG_1LD0LE_0LF1RF_0LA0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD1LG_1RD0RE_0RF1LF_0RA0LA_1RC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2574_20 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RB_1RA1RE_0RC1RF_1LG1RC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LB_1LA1LE_0LC1LF_1RG1LC_0RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2574_21 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RC_0LE0LA_0LF0RC_0RB0LG_0LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2574_22 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RC_0LE0LA_0LF0RC_0RB0LG_0LB1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2574_23 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RC_1RD1RA_1LF0RC_1LG0LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LC_1LD1LA_1RF0LC_1RG0RG_0LE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2574_24 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RC_1RG1RA_1LF0RD_1LG1LF_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LC_1LG1LA_1RF0LD_1RG1RF_1LE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
