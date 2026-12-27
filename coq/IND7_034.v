(* IND7_034.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 34) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_034_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LC1LA_0RB1RD_0LF0RE_1LG0RF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_---0LD_1LE1LD_0RF0LG_0RA1RF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1LA_0LE1RA_0LF0RG_1LF1LC_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_03 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_---1RA_1LF0LA_0RC0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_---1RA_1LF0LA_0RC1LF_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_---1RA_1RF0LA_0RC1LF_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RA_1LG0LE_---0RF_0LC1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RA_1LG0LE_---0RF_0LC1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RA_1RG0LE_---0RF_0LC1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD1RA_1RG0LE_---0RF_0LC1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_10 : ~halts (TM_from_str "1RB1LF_0RC---_1LC1LD_0RE1LA_1RA1RE_1RG0RF_0LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD---_1LD1LA_0RB1RE_0LG0RF_1LC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD---_1LD1LA_1RA1RE_1LB1RG_1LC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_13 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LD0RE_0LB1LF_1RA1RE_---0LG_1RB0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RA1RD_0RE0RD_1LC0RB_0LG---_1LF0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_15 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_0LB0LG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_16 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0RD_1RE1RD_0RC1LE_0RG0LG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_17 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RC_0LE0RB_1LE1LA_---1LG_0LC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_18 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RB_1LF1LE_---1LD_0RG1LB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_19 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RC_0RG0LE_1LA1LE_---0RC_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_20 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_0LE0RB_1LE1LA_---1LG_0LC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_21 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RG_1RA0LE_---1LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_22 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD1RE_1LD1LB_---0RF_1RA1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_23 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LC0LD_0RA0LF_1RA1RE_---0RC_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_034_24 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LC0LD_0RA1LF_1RA1RE_---1LC_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
