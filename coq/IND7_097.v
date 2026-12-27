(* IND7_097.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 97) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_097_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LF_1LA1RD_1LD1LE_1RG1RB_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_---1RB_0LG0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_---1RB_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_---1RB_1LG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_---1RB_1LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_---1RB_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0LG_1LA1RD_1LD1LE_0RG0LF_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1LG_1LA1RD_1LD1LE_---1RB_0RG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1LG_1LA1RD_1LD1LE_---1RB_1RG0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1LG_1LA1RD_1LD1LE_---1RB_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RG_1LA1RD_1LD1LE_---1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RB_0LA1RD_1LC1LE_0RG0LA_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1RD_1LD1LE_0RG1RB_0LE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_0LA0LF_1LF1LE_1LA1RF_0RD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_0LA1RD_1LF1LE_1LA1RF_1RD1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1LA---_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_16 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1LA1RD_1LF1LE_1LA1RD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_17 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1LA1RD_1LF1LE_1LD1RB_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1LA1RF_1LF1LE_1LA1RD_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1LD0LE_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LA_1RC1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_21 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LC_1LA0RE_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LC_1LA1RA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_0RE0LF_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_097_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RC_0RE1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
