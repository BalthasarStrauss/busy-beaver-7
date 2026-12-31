(* BEC7_2561.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2561) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_00 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RD1RC_1LE1RG_1LF0RF_1RC0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_01 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD0RC_1LA0RG_1LD0LF_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_02 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD0RC_1LA1LD_1LD0LF_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_03 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RD0RC_0LE0RA_1LG0LF_1LA1RE_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_09 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD0LC_0RA0LF_1RF1LA_1LG0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LE_1RD0RC_0LA0RF_1LF1RA_1RG0RA_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2561_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_1RC1LA_0RG0LF_0LA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1LD_1LC1RA_0LG0RF_0RA0RE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2561_12 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LA1RD_1RE0LF_1LD0RC_0RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_0RA1LD_1LE0RF_1RD0LC_0LA0RD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_13 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LE1RD_0RC1RA_1LF0RF_1RB0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RE1LD_0LC1LA_1RF0LF_1LB0RF_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_14 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LE1RD_0RC1RA_1LF0RF_1RB0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RE1LD_0LC1LA_1RF0LF_1LB0RF_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2561_17 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RD_1LE1RG_1RF0LE_0RC0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LD_1RE1LG_1LF0RE_0LC0RD_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2561_18 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RB_1RE1RA_0LF0LD_1LG0LF_0LA0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2561_20 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0LF_1LA0RE_1RF0LC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0RF_1RA0LE_1LF0RC_1LA1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2561_21 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD0LF_1LE---_1LF1LA_1RG1LC_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2561_22 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LF_1LE---_1LF1LA_1RG1LC_0LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2561_23 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1LF_1LE---_1RF1LA_1RG1LC_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2561_24 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB1RA_0LB0RF_1RB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LC_1RB1LA_0RB0LF_1LB1LG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
