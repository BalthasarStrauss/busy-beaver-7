(* IND7_125.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 125) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_125_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD0RF_0LA1RG_0LA1LE_1RD1RF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD0RF_0LB1RG_0LA1LE_1RD1RF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_02 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RD1LC_0RG0RE_0RF0LA_0RB1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_03 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RD1LC_0RG0RE_0RF1LB_0RB1RF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_04 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_05 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE0RG_0LF1LE_0LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_06 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE0RG_0LF1LE_1LB1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_07 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE0RG_0LF1LE_1RB1LE_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_08 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE0RG_0LF1LE_1RB1RD_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_09 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE0RG_1RB1LF_0LE1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_10 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_0LG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_11 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_0LG0LF_---1LE_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_12 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_0LG0LF_---1LE_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_13 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_0LB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_14 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_1LG0LF_---1LE_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_15 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1LA_1RG0LF_---1LE_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_16 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_0LF1LE_0LA1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_17 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_0LF1LE_1LB1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_18 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_0LF1LE_1RB1LE_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_19 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_0LF1LE_1RB1RD_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_20 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_0LG0LF_---1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_21 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0LE1RG_1RB1LF_0LE1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_22 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0LG1LF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_23 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0LG1LF_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_125_24 : ~halts (TM_from_str "1RB1LA_1LA1RC_---0RD_1RE1RD_0LF0LA_0LG1LF_1RB0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
