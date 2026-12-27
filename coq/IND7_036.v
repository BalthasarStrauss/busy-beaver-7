(* IND7_036.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 36) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_036_00 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0RE1LA_0RF0RF_1RG1RE_0LA0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_01 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0RE1LA_0RF0RF_1RG1RE_0LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RD1LC_1LG0RB_1RF1RE_1RD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD0RC_1LE1RD_0LF0RB_1LF1LA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB---_1LG0RE_1RF1RE_1RD1LF_0LB0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_05 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LC0LD_---0LE_0RF0RC_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_06 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RA1LD_1LC0RE_1LF1RD_0LG0LE_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_07 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RA1LD_1LC0RE_1LF1RD_1LG0LE_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_08 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RA1LD_1LC0RE_1LF1RD_1LG1RD_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RA_1LF0RA_0LB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RA_1LF0RA_1RA0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RA_1LF0RA_1RA1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RA_1LF1LC_0LB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_13 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RA_1LF1LC_1RA0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RB_1LF0RA_1LB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_15 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RC1RD_1RE0RB_1LF0RA_1RB0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_16 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0LA_0LE0RB_1LF1LE_0RG0LD_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_17 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0LG_0LE0RA_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_18 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1LF_0LD0LE_1LF1LE_0RA0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_19 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1LG_0LE0RA_---0LF_1LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_20 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LD0LE_1LF1LE_0RA0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_21 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LD0LE_1LF1LE_0RC0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_22 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE0LG_0RB0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_23 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE0RA_---0LF_0LG1LF_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_036_24 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RA_0LE0RA_---0LF_1LG1LF_0RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
