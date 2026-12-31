(* BEC7_2740.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2740) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2740_00 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RC_0RF0LA_0LA1LG_1LE0LB_1RE1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2740_01 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RE_0RA1LA_1RF0RE_0LG1LF_1RB0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2740_02 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RE_0RG1LA_1RF0RE_0LG1LF_1RB0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0101 *)
Lemma bec7_2740_03 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RG_1LE1RF_0LA0LF_0RC0LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD0LG_1RE1LF_0RA0RF_0LC0RE_0RE0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;1;0;0] [0;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [0;1;0;1] [0;1;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2740_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1RF1LA_1LC0LG_0LE1RD_1RB0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2740_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1RF1LA_1LC0LG_0LE1RD_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2740_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1RF1LA_1LC0LG_0LE1RD_1RB1RF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2740_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1RF1LA_1LC0LG_0LG1RD_1RB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2740_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE1LD_1RB0LG_1RD0RF_1RF0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=010 *)
Lemma bec7_2740_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LG_1LA0RF_1LC0LE_0LA1RG_1RD1LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E G [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_0LF1LD_1RG1LD_1LG0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_12 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_0LF1LD_1RG1LE_1LG0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_13 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_0LF1LD_1RG1RD_1LG0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_14 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE0RG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_15 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE0RG_1LD0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_16 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE0RG_1LE0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_17 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE0RG_1RD0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_18 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE0RG_1RF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_19 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_---0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_20 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_21 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_0LA0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_22 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_0LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_23 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_0LE0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2740_24 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_0LA1RA_1LF1LD_0LE1RG_0LF0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
