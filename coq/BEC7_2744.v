(* BEC7_2744.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2744) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2744_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RA_0LF1RE_1LF---_1LA0LG_1LF0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2744_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RA_0LF1RE_1LF0RG_1LA0LE_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2744_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RG_0LF1RE_1LF0LD_1LA0LE_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2744_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RE_1LB0RF_1LF0RF_1LA0LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2744_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RF_1LD0LA_1LF1RE_1LA0LG_---0LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2744_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0RG0LE_1LA1LF_0LB1RD_---1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2744_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1RG0LE_1LA1LF_0LB1RD_---0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2744_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1RB0LE_1LA1LF_0LB---_0LB1RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2744_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1RB0LE_1LA1LF_0LB---_1LG1RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2744_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_---0LE_1LA1LF_0RD0LG_0LF0LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2744_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_---1RA_1LA0LF_1LA0LG_1RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2744_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0LF0LA_1LA0LD_1LB0LG_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2744_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1RF0LA_1LD1RD_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_1LF0RA_1RD1LD_---1LG_1RB0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2744_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_---0LA_1LA1LF_0LA0LG_0LC1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2744_15 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RF_---0RE_1LA1LF_0LA0LG_0LC1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2744_17 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RB_0LA1LG_1LF1RF_1LD0LA_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2744_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RB_0LA1LG_1RD1RF_1LD0LA_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2744_19 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RD_1LA0LF_1LD1RC_1LD0LG_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2744_20 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0LA---_1LA0LF_0LD1RE_0LE0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2744_21 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0LA---_1LA0LF_0LD1RE_0LE1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2744_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LF_0LE1LD_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2744_23 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0LA---_1LA0LF_0LD1RE_0LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2744_24 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0LE---_1LA0RF_1LD0LE_1RC1RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
