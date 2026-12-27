(* IND7_105.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 105) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_105_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RA_0LE1RC_1RD1LE_0LG1LA_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LC0RD_0LE0LA_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LC0RD_0LE1LB_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0LG_---0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0LG_0LE0RC_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0LG_0LE0RD_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RC_---0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RC_0LE0RC_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RC_0LE0RD_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RC_0RA0LE_1LA1RE_1LE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_0LE0LB_1LA1RE_1LE1LF_0LB1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_11 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_0LE0LB_1LA1RE_1LE1LF_0LG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_0LE0LB_1LA1RE_1LE1LF_1LC1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_0LE0LG_1LA1RE_1LE1LF_0LG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0LG_0LD0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RC_0LD0LE_1LA1RE_1LE1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RC_0LD1LE_1LA0LF_1LC1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_17 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RE_0LE1RG_0RC0LA_1LB1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_18 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LC0RD_1RE1RD_0LF1RG_1LA1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RC_0LD0LE_1LA1RE_1LE1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_20 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RC_0LD1LE_1LA0LF_1LC1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_21 : ~halts (TM_from_str "1RB0LG_0LC0LD_1RF1LD_1LE1RA_1LC1RE_---0RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_22 : ~halts (TM_from_str "1RB0LG_0LC0RC_---1RD_0RE0RC_0LF0LA_1LA1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_23 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LD1LC_1LE1RA_1RE0RF_1RF0LD_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_105_24 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_---0RE_1RF1RE_0LA1LC_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
