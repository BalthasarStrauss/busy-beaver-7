(* IND7_074.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 74) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_074_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RA_---0LB_0LE0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RA_---0LB_0RA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RA_---0LB_1RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RD_---0LB_0LE0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RD_---0LB_0RA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RD_---0LB_1LE0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF1RD_---0LB_1RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RE_0LF1RA_0RA0LB_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RE_0LF1RA_1LD0LB_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RE_0LF1RA_1LG0LB_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RF_0LE0LB_1RB1RA_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1RC_0RE0LB_---0RF_1LE0RA_0RC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_12 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1RC_1LE0RA_0LE0LF_1LC1LF_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_13 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1RC_1LE0RA_0LE0LF_1LC1LF_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_14 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_0RC0LE_1LF1LE_0LD1RF_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_15 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RB_1LE1LD_0RF1LB_0RA1RF_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_16 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RC_1LE0RA_0LB---_1LC1LF_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_17 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RC_1LE0RA_0LB---_1LC1LF_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_18 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RB_1LF1LE_---1LD_0RG1LB_0RA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_19 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RB_1LF1LE_---1LD_0RG1LB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_20 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LB_0LF0RE_0RA0RC_1LF1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_21 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RC_0LE0RC_1LE1LF_0RA0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_22 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RC_0LE0RC_1LE1LF_0RA0RD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_23 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RC_0LE1RD_1LE1LF_0RA0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_074_24 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RC_0LE1RE_1LE1LF_0RA0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
