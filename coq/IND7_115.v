(* IND7_115.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 115) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_115_00 : ~halts (TM_from_str "1RB0RF_0LC1RB_0LD0RB_1LE1RD_1RF0LG_---1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_01 : ~halts (TM_from_str "1RB0RF_0LC1RB_0LF0LD_1LE1LD_1LC1RE_0RG0LF_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_02 : ~halts (TM_from_str "1RB0RF_0LC1RB_0LF0LD_1LE1LD_1LC1RE_0RG1RA_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_03 : ~halts (TM_from_str "1RB0RF_0LC1RB_0LF0LD_1LE1LD_1LC1RE_1RG1RA_1LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_04 : ~halts (TM_from_str "1RB0RF_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1RG_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_05 : ~halts (TM_from_str "1RB0RF_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1RG_1LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_06 : ~halts (TM_from_str "1RB0RF_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1RG_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_07 : ~halts (TM_from_str "1RB0RF_0LC1RB_1LF0LD_1LE1LD_1LC1RE_1LG1RA_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_08 : ~halts (TM_from_str "1RB0RF_0LC1RB_1LF0LD_1LE1LD_1LC1RE_1RA0RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_09 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_10 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---0RG_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_11 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---1LG_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_12 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---1RG_1LB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_13 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_---1RG_1RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_14 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_0RG0LF_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_15 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RE_0RG1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_16 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RG_---1RA_0LG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_17 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RG_---1RA_1LC1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_18 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LD_1LC1RG_---1RA_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_19 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LG_1LC1RE_---1RA_1LE1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_20 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RA0LD_1LE1LG_1LC1RE_---1RA_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_21 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RF0LD_1LE1LD_1LC1RE_---1LG_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_22 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LC0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_23 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LC1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_115_24 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
