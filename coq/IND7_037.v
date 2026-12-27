(* IND7_037.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 37) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_037_00 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE0RA_---0LF_1LG1LF_0RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_01 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE0RC_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_02 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_03 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_04 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1LG_1LE---_0RF0LC_1RG0RF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_05 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LD0LE_1LF1LE_0RA0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_06 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LD0LE_1LF1LE_0RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_07 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0LG_0RB0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_08 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RA_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_09 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RA_---0LF_1LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_10 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RA_---0LF_1LG1LF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_11 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RA_---0LF_1LG1LF_0RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_12 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RA_---0LF_1LG1LF_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_13 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RC_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_14 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RC_---0LF_1LG1LF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_15 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE0RC_---0LF_1LG1LF_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_16 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_17 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_18 : ~halts (TM_from_str "1RB1RA_0RC0LD_0LD0RF_1LE1LD_1LB1RE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_19 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LA0RF_1LE1LD_1LB1RE_---0RG_1RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_20 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_0LE1LF_0RF---_0RG0RA_1RF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_21 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_0LE1LF_0RF---_0RG0RA_1RF1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_22 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_0LE1LF_0RF---_0RG0RA_1RF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_23 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LF_0RF---_0RC0RG_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_037_24 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LF_0RF---_1LB0RG_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
