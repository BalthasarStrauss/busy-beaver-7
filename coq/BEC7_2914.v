(* BEC7_2914.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2914) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2914_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LB0LD_1RA0LE_1LF0LF_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2914_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LB0LD_1RC0LE_1LF0LF_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_0LG1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_0RG1LC_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_1LD1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_1RD1LC_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_1RC0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_1LC0RD_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_05 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0LE1RF_1LB0RA_1RC1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0RE1LF_1RB0LA_1LC1LC_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_06 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0RE---_1LG1RF_0RD0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0LE---_1RG1LF_0LD0LA_0RA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_0RE---_1LG1RF_1RC0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_0LE---_1RG1LF_1LC0LA_0RA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_08 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0LE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0RE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2914_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LD_1LB0RE_0LG1RF_0RG---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RD_1RB0LE_0RG1LF_0LG---_0RC0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LB1RF_1RD1RE_0LC---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1RB1LF_1LD1LE_0RC---_1LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_11 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_0LE0LC_0RB---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_0RE0RC_0LB---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_0LE0LC_1RC---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_0RE0RC_1LC---_1RG1LF_1RB0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_1LE0LC_0RF---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_1RE0RC_0LF---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_1LE0LC_1RF---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_1RE0RC_1LF---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2914_15 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA0LD_1LE1LF_0RD---_1LC0LF_0LE0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A A [1] [1] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2914_16 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA0LD_1LE1LF_0RD---_1LC0LF_1LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2914_17 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA0LD_1RA1LE_1LC0LF_---0LE_1LB0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2914_18 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA0LD_1RA1LE_1LC0LF_---0LG_1LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_19 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LD0LC_0RE0RC_0RG1RF_1RE---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RD0RC_0LE0LC_0LG1LF_1LE---_1RB0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LG1LD_1LE1RE_0RF0LC_0RB1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1RG1RD_1RE1LE_0LF0RC_0LB1LF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2914_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_0RD0LE_1LF0LF_1RG1LE_---0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E A [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2914_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_1RC0LE_1LF0LF_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2914_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1LB1RG_---0RF_1RB1RC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1RB1LG_---0LF_1LB1LC_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2914_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_---0RE_0RB0RD_1LB1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_---0LE_0LB0LD_1RB1LC_1RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
