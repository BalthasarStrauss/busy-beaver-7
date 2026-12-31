(* BEC7_2504.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2504) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_00 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RF0LD_1LG---_1LB0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_01 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_0RD1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_02 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_1LD0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_03 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_1LD0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_04 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_1LD1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_05 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RA_1LB1LF_0RG0LD_1LE---_1LE1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2504_06 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RA_0RG1LE_1LB1LF_0LB0RD_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2504_07 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RA_1LG1LE_1LC1LF_0RD0LD_1LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2504_08 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RA_1RG1LE_1LB1LF_0LB0RD_---0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)
Lemma bec7_2504_09 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD0RG_1RG1LE_1LB1LF_0LB0RD_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2504_10 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LC_1RE0LE_1RA1LF_1LA0LG_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2504_11 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1RA_0RB1LE_1LB1LC_1LG0RD_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2504_12 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB0RC_0LE0LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2504_13 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB0RC_0LG0LC_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2504_14 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB0RC_0LG0LC_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2504_15 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB0RC_1LG0LC_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2504_16 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB1RF_0LG0LC_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2504_17 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RA1LC_1LB1RF_1LG0LC_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2504_18 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LE_1RC1LC_1LB1RF_1LG0LC_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2504_19 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RA_1RB0LE_1LG1LC_0RE0LG_1LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2504_21 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0RE0LD_1LC0LA_1LG0LF_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D A [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2504_22 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0RE0LD_1LC0LA_1LG1RG_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2504_23 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0RA_0LE---_1LB0LF_0LE1LG_0LA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2504_24 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD1LD_1LE1LA_0LB0LB_0LC0LG_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [0] [1] [0;0;0] [0;0;1] [0;1;0] [0;0;1] 15000%N. Qed.
