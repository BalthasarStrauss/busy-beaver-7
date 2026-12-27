(* IND7_079.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 79) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_079_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LA1LD_1RE0LC_0RB1LE_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1LD_1LE0LG_1LF0RB_1RD---_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_02 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD0LG_1RA---_1RF1RE_0RG0RF_0RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_03 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD1LF_1RA1LG_1RD1RE_---1LB_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_04 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD1LG_0RD1RA_1RF1RE_0RA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_0LE0LC_0RA0RF_1LD1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_0LE0LC_0RA1LG_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0LE0LC_0RF---_1RA1RF_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_1LE0LC_0RB1LE_1RA1RF_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RC1LD_0LE0LG_0RA0RB_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RE1LD_0LB0LC_---0RA_1LD1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE0LC_0RF0RE_1RB0LA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF0RC_---1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF1LE_---1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_1LF1RF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE0LC_0LF0RC_0RC---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF1LD_0LE0LC_1RF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_17 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LD1LC_1LF1LE_---0RC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_18 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD1LE_---0LC_1LF1LD_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_19 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD0RE_1RA1LG_1RF1RE_1RC1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_20 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD1LC_1LE0RB_---1LF_1LG0LE_0RD0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_21 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LC1LD_0RB0LC_---0RF_1RA1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_22 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_0RA1LE_1LF0RE_0LG0RC_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_23 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE0LE_1RG0RF_1LF0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_079_24 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RG_0RE1LF_1RC0LE_0RE0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
