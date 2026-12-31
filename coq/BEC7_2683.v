(* BEC7_2683.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2683) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2683_00 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0LG_1RE1RC_1LF1LB_---1LE_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_01 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0RF_1RE1LF_1LF0RG_1LA0LE_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_02 : ~halts (TM_from_str "1RB1LC_1RC0RB_0RD0RF_1RE1LF_1LF1RG_1LA0LE_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_03 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LA1RD_1RG0LE_---1LF_0RA1LD_0LB0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_04 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_1RE0LD_0LA0RF_0LG1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LE_1LE0RD_0RA0LF_0RG1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_05 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_1RE0LD_0LA0RF_1RC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LE_1LE0RD_0RA0LF_1LC0LG_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_06 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RE_1RE0LD_0LA0RF_1RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LE_1LE0RD_0RA0LF_1LC1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2683_07 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RG_0LA1LE_0LF1LA_0LD0LB_---1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2683_10 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD---_0LG0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2683_11 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD1RC_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2683_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD1RE_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2683_13 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD0LE_1LE0RB_1RG0LF_1LC1LD_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2683_14 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD1LE_0LA1LD_0LG1LF_0RF1LA_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2683_15 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD1LE_0LA1LD_0LG1LF_1RB1LA_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2683_16 : ~halts (TM_from_str "1RB1LC_1RC0RC_1LD0RG_1LE1RB_0LA1LF_---0LD_0RB0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [0;1;1] [1;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2683_17 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RE_0RF0LE_0LG0LD_1RA---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LE_0LF0RE_0RG0RD_1LA---_1LB1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2683_18 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RE_0RF0LE_0LG0LD_1RA---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LE_0LF0RE_0RG0RD_1LA---_1LE1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2683_19 : ~halts (TM_from_str "1RB1LC_1RC0RD_1RD0LG_0RE0RB_1LF1RF_0LD---_1RA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2683_20 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LD_1RA1LD_0RF0RB_0LF0RG_1RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2683_21 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LD_1RA1LD_0RF0RB_0LF1RG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2683_22 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LD_1RA1LD_0RF0RB_0LG1RG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2683_23 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0LD_1RA1LD_0RF0RB_1LG1RG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
