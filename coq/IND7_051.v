(* IND7_051.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 51) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_051_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_1RC---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_1RG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1RG1LD_0RE0RC_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF1LE_---0LD_0LG0RC_0RG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF1LE_---0LD_0RG0RC_0RG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG0LE_---0LF_1RG1RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG0LE_---1LF_1RG0LE_0RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG1LE_---0RF_0RA0LC_0RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG1LE_---0RF_1LG0LC_1RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LG1RE_---1LF_1RG0LE_0RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RB0LE_---1LF_0LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RB1RE_---1LF_0LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RB1RE_1LG1LF_1LD0LE_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RC0LE_0LF1LD_0LG0RB_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RC0LE_1LF1LD_0LG1LF_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RF0LE_---1LD_1LG1LF_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RF0LE_---1LD_1LG1LF_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RF0LE_---1LD_1LG1LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RF0LE_---1LD_1RG1LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0RG0LE_---0LF_0LC1RC_1RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LE0LD_0LF0LG_0RB0RD_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LE0LD_0LF1LF_0RG0RD_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LE0LD_0LF1LF_0RG0RD_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LE0LD_0LF1LG_0RB0RD_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_051_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LE0LE_0RG0RF_0LC1LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
