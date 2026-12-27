(* IND7_024.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 24) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_024_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_1LE0LG_0RB1LE_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_0RB0LG_0RA0RB_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_0RB1LG_0RA0RB_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1RC0LG_0RA0RB_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1RC1LG_0RA0RB_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1RC1LG_0RB1LE_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE0RC_0RB1LE_1RA1RF_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LC_0RF---_1RA1RF_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LC_1LA---_1RA1RF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LC_1LA---_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LC_1RA---_1RA1RF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1LC_1RA---_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1LE1RC_0RB1LE_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1LD_0RE0LC_---0LF_1RA1RF_0RD0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG1RD_1RA1LE_---0LD_0LC1RF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_15 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_0LE0LG_0RB0RA_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RB0LD_0LE1LG_0RB0RA_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RE0LD_0LE1LC_1RA0RA_---1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RE0LD_0LE1LC_1RA0RA_0LG1RF_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF0LD_0LE0LG_0RC0RA_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RF0LD_0LE1LG_0RC0RA_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_21 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LC0LD_1LE0LG_0RB0RG_1RA1RF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_22 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LB0LE_0RB0RD_1RG1RF_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_23 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LE1LC_0RB0RG_1RA1RF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_024_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LE1LC_0RB0RG_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
