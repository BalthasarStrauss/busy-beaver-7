(* IND7_113.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 113) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_113_00 : ~halts (TM_from_str "1RB0RF_0LC0LF_---0LD_1LE1RD_1RF0LG_---1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_01 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD0RB_1LE1RD_1RF0LG_---1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_02 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LF0LD_1LE1LD_1LC1RE_0RG1RA_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_03 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LF0LD_1LE1LD_1LC1RE_1RG1RA_1LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_04 : ~halts (TM_from_str "1RB0RF_0LC0LF_0RB0LD_1LE1LD_1LC1RE_1RG1RA_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_05 : ~halts (TM_from_str "1RB0RF_0LC0LF_0RB0LD_1LE1LD_1LC1RE_1RG1RA_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_06 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LF0LD_1LE1LD_1LC1RE_0RG1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_07 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LF0LD_1LE1LD_1LC1RE_1LG1RA_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_08 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LF0LD_1LE1LD_1LC1RE_1RG1RA_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_09 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_10 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_11 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---0RG_0LC1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_12 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---1LG_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_13 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RE_---1RG_1RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_14 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RG_---1RA_0LG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_15 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LD_1LC1RG_---1RA_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_16 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0LD_1LE1LG_1LC1RE_---1RA_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_17 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RG1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_18 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LF0LD_1LE1LD_1LC1RE_0RG1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_19 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_20 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_21 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---0RB_0RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_22 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1LG_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_23 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_113_24 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
