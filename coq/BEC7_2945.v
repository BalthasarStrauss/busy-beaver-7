(* BEC7_2945.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2945) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2945_03 : ~halts (TM_from_str "1RB1RC_0LB0RC_0RD0RB_1LE1LG_1LF---_0LG1LG_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2945_04 : ~halts (TM_from_str "1RB1RC_0LB0RC_0RD0RB_1LE1LG_1LF---_0LG1RG_1RA1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2945_05 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RD0LB_1RE---_1LF0RE_1RC1RG_0LC1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2945_06 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RD0LB_1RE---_1LF0RG_0LC1LF_1RB0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2945_09 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RF1LD_1LE0LC_0RD0LF_1RB0RG_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2945_10 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RF1LD_1LE0LC_0RD0LF_1RB1RG_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2945_11 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RA1LD_0LE1LG_1LF0LG_1RB0RA_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_12 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RD1LC_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_13 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RD1LC_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_14 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RD1LC_0LF1LE_0LF1LG_1RA0LE_1LF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_15 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RA1LD_1RE1LD_---1LF_1LG0LG_1RA0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_16 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RD1LC_0LG1LE_1LF0LF_1RA0LD_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_17 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RD1LC_1LG1LE_1LF0LF_1RA0LD_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_18 : ~halts (TM_from_str "1RB1RC_0LC0RB_1RD1LC_1RB1LE_1LF0LF_1RA0LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_19 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LF_0LD0RE_1LE1LG_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_20 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LF_0LD1LF_0RB1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_21 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LF_0LF0RE_0RC1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2945_22 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LD1LC_1RA0LF_0LF0RE_1RA1LG_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2945_23 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RC1LD_0LE1LF_1RA0LG_0LC---_1LE1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2945_24 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RF1LD_0LE1LB_1RA0LG_0RC---_1LE1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.
