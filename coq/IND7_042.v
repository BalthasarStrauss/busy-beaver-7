(* IND7_042.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 42) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_042_00 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LA_0LE0RA_---1LF_0LG1LF_1RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_01 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LA_0LE0RA_0LF1LE_1RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_02 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LA_0LE0RA_1LF1LE_0RA0LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_03 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LA_0LE0RA_1LF1LE_1RB0LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_04 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LA_1LE0RA_---0LF_0LG1LF_1RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_05 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD0LF_0LE0RA_1LF1LE_1RB0LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_06 : ~halts (TM_from_str "1RB1RA_0RC1LG_0RD0LE_0LE1RF_1LE1LC_---0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_07 : ~halts (TM_from_str "1RB1RA_0RC1LG_0RD0LE_1LB1RF_1LE1LC_---0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_08 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0LA_0LE0RA_0LF1LE_1RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_09 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0LA_0LE1RB_0LF1LE_1RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_10 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD0LG_0LE0RA_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_11 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD0RF_0LD0LE_1LB1LE_1RG1RC_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_12 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD0RG_0LE---_0RA0LF_1LB1LF_1RE1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_13 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1LF_0LD0LE_1LF1LE_0RA0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_14 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1LG_0LE---_0LG0LF_1LC1LF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_15 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1LG_0LE0RA_---0LF_1LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_16 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LD0LE_1LF1LE_0RA0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_17 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LD0LE_1LF1LE_0RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_18 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE0LG_0RB0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_19 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE0RA_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_20 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE0RA_---0LF_1LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_21 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE0RA_---0LF_1LG1LF_0RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_22 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE0RC_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_23 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_042_24 : ~halts (TM_from_str "1RB1RA_0RC1RB_1LD1RA_0LE1LG_0RB0LF_0LD1LF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
