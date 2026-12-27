(* IND7_100.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 100) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_100_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_1LA1RD_1LD1LE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LA1RD_1LD1LE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA1RD_1LD1LE_---1RB_0LG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LG_1LA1RD_1LD1LE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA1RD_1LD1LE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0LG_---1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0LG_1LA0RC_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RC_---1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RC_0LA1LA_1LF1LE_1LA1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RC_0RA1LA_1LF1LE_1LA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RC_1LA0RC_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0LG_0LD1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RC_0LD1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LC1LD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LC1RD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RD_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_19 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD1RG_0LD1LA_1LF1LE_0LA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_20 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB0RG_---0LE_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_0LG0LF_---1LE_1LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_22 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1LG0LF_---1LE_0LA0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_23 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1LG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_100_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LC_0LA0RB_1LG0LF_---1LE_1LB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
