(* IND7_045.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 45) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_045_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_01 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LG1LD_0RA1LE_---0RF_0RB1RF_0RD0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_02 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RF1RD_0LB0RE_1LD0LA_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_03 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RF1RD_1LE1RD_---0LB_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_04 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RG1RD_0LE1RE_1LF0RA_1RA0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_05 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_0LE0LB_0RE0RF_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_0RE0LB_---0RF_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_07 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_0RE0LB_---0RF_1LA0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_08 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_0RE0LB_0RF0LD_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_09 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_0RE0LB_1RF0RF_0RA0RG_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_10 : ~halts (TM_from_str "1RB1RA_1LC1LD_0LE0RB_1RC0RA_1LF1LE_0RA1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_11 : ~halts (TM_from_str "1RB1RA_1LC1LD_0LE0RB_1RC0RA_1LF1LE_1RB1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_12 : ~halts (TM_from_str "1RB1RA_1LC1LD_1LB1RC_---0LE_1LF1LE_0RG0RC_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_13 : ~halts (TM_from_str "1RB1RA_1LC1LD_1LE0RB_1RC0RA_---0LF_1LG1LF_0RA0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_14 : ~halts (TM_from_str "1RB1RA_1LC1LD_1LE0RB_1RC0RA_---0LF_1LG1LF_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_15 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LD1LB_0RE1RF_0RA---_1LG0RD_0RF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_16 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RF0LD_0LE0LE_0LB1LE_---0RG_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_17 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RF0LD_0LE0LG_1LA1RE_---0RE_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_19 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD1RC_0RG0LE_0LF1LE_0RB0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_20 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD1RC_1RF0LE_0LF1LE_0LB0RA_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_21 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD1RC_1RF0LE_0LF1LE_0RB0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_22 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LF0LD_0LE1LG_0RF0RA_1RE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_23 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LG1RD_0LF1LE_---0LD_0RG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_045_24 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE1LC_0RF1LE_1LG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
