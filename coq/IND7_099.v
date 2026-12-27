(* IND7_099.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 99) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_099_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0LA_1LA0RA_1LF1LE_1LA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1LE_1LA1RD_1LF1LE_1LD0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD0LA_0LD0RE_1LF1LE_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RG1LD_1LA1LC_1RE1RF_0LD0LF_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RC_---1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RC_0LA1LA_1LF1LE_1LA1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RC_0RA1LA_1LF1LE_1LA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD1RC_1LA0RC_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD1RC_0LD1LA_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD1LC_0LA1RD_1LF1LE_1LA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_10 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RB1RC_0LA1RG_1LF1LE_1LA1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_11 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LA0RD_1LF1RC_0LF---_1LG1LD_1LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_12 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0LD_1LB1LD_0LA0RF_---0RG_0RC1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_---0RE_1RF1RE_0LG0LC_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RA0RD_0RF1LB_1RC1LE_0RB1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_15 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LC_0LA1RD_1LF1LE_1LA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_16 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_---1LA_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_17 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1LA0RC_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_18 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_1RD1LA_1LF1LE_0LA1RF_1RD1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_19 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0LG_---1LA_1LF1LE_1LA1RF_0RA1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_20 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0LG_---1LA_1LF1LE_1LA1RF_0RA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_21 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_0LD1LA_1LF1LE_0LA1RF_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_22 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_0LD1LA_1LF1LE_0LA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_23 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_1LA1RD_1LD1LE_1RG1RB_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_099_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_1LA1RD_1LD1LE_---1RB_0LG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
