(* IND7_084.v — 24 machine-checked axiom-free BB(7) Inductive72 proofs (shard 84) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_084_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_0RE1RG_---0RB_1RG1RE_1LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RG_1LA0LF_1LB1LE_0LF1RC_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_02 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0RE_1LC1LG_1RF1RE_1RC1LF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0LD_1LB0RD_0RA0RD_1RG1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_04 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE1LD_1RE1LG_0RB1LE_1RA1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_1LE0LC_0RB0RC_1RA1RF_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE1LD_0LE0LC_0RB0LG_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF1LE_1RB0LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RB_1RE0RA_0LF0LC_1LD1LE_1LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_0RA1LE_1LF0RE_0LG0RA_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_10 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE0RF_1LE0LF_1RC1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_11 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RG_0RE1LF_1RC---_1LF0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE---_1LE1LF_0LG0LE_0RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_13 : ~halts (TM_from_str "1RB1RA_1LC1LF_---0LD_0LE0LG_0RF0RA_1RE1LF_1RD0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RD1LE_1LF0LD_0LG---_0RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_0RC0RG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_0RG1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_1RC0LG_0RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_1LG0LD_0RD---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF1LE_---0LD_0LG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF1LE_1LG0LD_0RG---_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LB_---1LF_0LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LF_1LG0LD_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_084_23 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1LF_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
