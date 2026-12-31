(* BEC7_2943.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2943) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2943_00 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_1LE0LG_1LF---_1RC0LF_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_1RE0RG_1RF---_1LC0RF_0LF0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2943_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_1LE1RC_1LF---_1RC0LF_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_1RE1LC_1RF---_1LC0RF_0LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2943_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_1LE1RC_1LF---_1RC0LF_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_1RE1LC_1RF---_1LC0RF_0LF0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2943_03 : ~halts (TM_from_str "1RB1RB_1RC0RG_0RD1RA_1LE1RC_1LF0RE_1RC0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_0LD1LA_1RE1LC_1RF0LE_1LC0RF_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2943_04 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0LA_1LE0LG_1RA1LF_1RC0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD0RA_1RE0RG_1LA1RF_1LC0RF_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2943_05 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0RA_1LE1RF_1RC1LD_1RE0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD0LA_1RE1LF_1LC1RD_1LE0RE_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2943_06 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0RA_1LE1RF_1RC1LD_1RE0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD0LA_1RE1LF_1LC1RD_1LE0RE_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2943_07 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0LG_---1LE_1LF0LE_0RG0LC_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0RG_---1RE_1RF0RE_0LG0RC_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2943_08 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RF_---1LE_1RC0LE_0RB1RG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LF_---1RE_1LC0RE_0LB1LG_0RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2943_09 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RF_---1LE_1RC0LE_0RB1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LF_---1RE_1LC0RE_0LB1LG_1LB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2943_11 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD0RE_0RF0LE_0LA0LD_1RG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LD_1RD0LE_0LF0RE_0RA0RD_1LG---_1LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2943_12 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0RF_1RA1LB_0RG0LF_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD0LF_1LA1RB_0LG0RF_0RA0RE_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F E [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2943_13 : ~halts (TM_from_str "1RB1RB_1RC1RE_1RD1RA_1LE0RC_0RG1LF_1RD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1LD1LA_1RE0LC_0LG1RF_1LD0RF_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2943_15 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RE_1RA0LE_0LA0LF_0RG0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LE_1LA0RE_0RA0RF_0LG0RE_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2943_16 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RF_1LB0LE_1LC0LE_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LF_1RB0RE_1RC0RE_0RA0LB_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2943_17 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD0RA_0RE0LD_1LF1RB_1LD---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LG_1LD0LA_0LE0RD_1RF1LB_1RD---_0LC0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_2943_18 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD1LE_1LC---_1RA0LF_0LC1LF_0RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2943_19 : ~halts (TM_from_str "1RB1RC_0LA---_0LC0RD_1LE0RE_1RF0LE_0RG1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0RC0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2943_20 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LC_0LE0RG_1RG1LF_1LC0RD_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0RC_0RE0LG_1LG1RF_1RC0LD_1LF0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2943_21 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LC_0LE0RG_1RG1LF_1LC0RD_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0RC_0RE0LG_1LG1RF_1RC0LD_1LF1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2943_22 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RC_1RE0RA_1LF1RG_1RD1LE_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LC_1LE0LA_1RF1LG_1LD1RE_1LF0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
