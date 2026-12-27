(* IND7_056.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 56) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_056_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF1LE_---0LD_1LG0RB_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_---0LF_0RC1RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_---0RF_0LC---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_---0RF_0LC0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_---0RF_0LC1RA_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_---1RF_0LF1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_0LF0RE_1LD---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0LE_0LF1RE_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG0RE_0LF1LE_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG1LE_---0RF_---0LC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RG1LE_---0RF_1LD0LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1LG0LE_---0RF_0LC1RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1LG0LE_---0RF_0LC1RA_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1LG0LE_---1RF_0LC1RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1RG0LE_---0RF_0LC1RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1RG0LE_---0RF_0LC1RA_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1RG0LE_---1RF_0LC1RA_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_---1LD_0LG0RC_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_---1LD_0RG0RC_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_---1LD_0RG0RC_0RA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_---1LD_0RG0RC_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_---1LD_1RG0RC_1LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_0RG1LD_0RE0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF0LE_1LF1LD_1RE0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_056_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
