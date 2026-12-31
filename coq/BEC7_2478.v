(* BEC7_2478.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2478) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2478_00 : ~halts (TM_from_str "1RB0RA_0LC1LF_---1LD_1LE0LG_0LF1LC_1RF1RA_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2478_01 : ~halts (TM_from_str "1RB0RA_0LC1LF_---1LD_1LE0LG_1RF1LD_0RC1RA_0LD1RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2478_02 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LD1LD_0LE0LA_0RF1LB_1RA1LG_1RE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2478_03 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0LE_---1LG_0RG1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2478_04 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0LE_---1LG_1RA1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2478_05 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0LG_---1LG_1RA1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2478_06 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB1LC_1RA0RB_---1LG_1RA1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_07 : ~halts (TM_from_str "1RB0RA_0LC1LF_0RB1LD_1LE0LG_1LC1LC_1RF1RA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2478_10 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE1LD_1LC0LF_---1RA_0LD1RG_0RC0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2478_11 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RE1LD_1LC0LF_---1RA_0LD1RG_0RC1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2478_12 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF0LD_0LE0RA_0RC1LG_1RD1LB_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_13 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LF_1LC1LC_0LD1RG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_14 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_0RB0RB_1LC1RA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_15 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_0RB1LC_1LC1RA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_16 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_1LC0RB_1LC1RA_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_17 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_1LC0RG_---1RA_0LD0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2478_18 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RF1LD_1LE0LG_1LC1LC_1RA0RB_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2478_19 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_1LB1LC_1RF0LG_0RB---_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2478_20 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LE1LD_1LB1LF_1RA0RB_0LE---_1LA1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2478_21 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_1LE1LC_0LC---_1RA0RB_1LA1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2478_22 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LC_0LE0LF_1RE1RA_---1LB_1LC0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2478_23 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LC_0LE0LF_1RE1RA_---1LB_1LC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2478_24 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LC_0LE0LF_1RE1RA_---1LB_1RC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
