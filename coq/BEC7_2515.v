(* BEC7_2515.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2515) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2515_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE0RA_0RF1LG_1RC1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE0LA_0LF1RG_1LC1LF_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2515_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_0RE1RG_1LB---_1RG0RB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RF0RD_0LE1LG_1RB---_1LG0LB_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2515_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_1LE1RG_1LA1LC_---1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RF0RD_1RE1LG_1RA1RC_---1RD_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_03 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_0LA0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_0RA0LG_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_04 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_0LA0RG_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_0RA0LG_1LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_05 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_0LA0RG_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_0RA0LG_1LD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_06 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_1LC0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_1RC0LG_1RA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_07 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_1LC0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_1RC0LG_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_08 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF---_1LC0RG_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF---_1RC0LG_1RF1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_09 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF1RE_0RG0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF1LE_0LG0LE_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2515_10 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RA0LD_1RE1LB_0RF1RE_1RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LC_1LA0RD_1LE1RB_0LF1LE_1LG0LE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2515_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1RB0LF_1LD0RE_0LG0RF_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2515_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1RB0LF_1LD0RE_0LG1LC_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2515_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1RB0LF_1LD0RE_1LG1LC_1RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2515_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE1LD_1LC1LA_0RF1RE_1RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE1RD_1RC1RA_0LF1LE_1LD0RG_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2515_18 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LC_1LB1RE_---1RF_0RB0RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0LD0RC_1RB1LE_---1LF_0LB0LD_1LB1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2515_20 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LF1RD_1RC0RE_1RC1RB_0LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1RF1LD_1LC0LE_1LC1LB_0RA0RF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat D F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2515_21 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RC_0LE0LA_0LF0RC_0RB0LG_0LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2515_22 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RC_0LE0LA_0LF0RC_0RB0LG_0LB1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2515_23 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RG_1RF0LE_0LD1LC_1RC0RA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LG_1LF0RE_0RD1RC_1LC0LA_1LC0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2515_24 : ~halts (TM_from_str "1RB0RB_1RC0LB_0RD1RC_1LE1RF_1LB0RE_---1RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RB_0LD1LC_1RE1LF_1RB0LE_---1LG_0RE0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
