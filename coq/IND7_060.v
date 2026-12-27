(* IND7_060.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 60) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_060_00 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF0LE_---1LD_0RC1LF_1RC1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_01 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF0LE_---1LD_0RC1LF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_02 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1RF0LE_---1LD_0RC1LF_0RG1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_03 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1RF0LE_---1LD_0RC1LF_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_04 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0LG_0RG0LE_1RA0LF_0LC1LF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_05 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD0RA_0LF0LE_---0LF_1LG1LF_0RC0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_06 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1LC_0RF0LE_0RA0LC_---0RG_1RE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_07 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1LG_0RD0LE_0RB0LF_0LC1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_08 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD1LC_0LE0RA_---1LF_1LG0LE_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_09 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD1LC_0LE0RA_---1LF_1LG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_10 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD1LC_0LE0RA_---1LF_1RG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_11 : ~halts (TM_from_str "1RB1RA_1RC1RD_0RD1LC_1LE0RA_1LE1LF_---0LG_0RA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_12 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RA_1LD0LE_---0LF_0RA0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_13 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0RA_1LD0LE_---0LF_1LG0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD1LC_1LD1LE_0RG0LF_0RA0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_15 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD1LC_1LE0RA_1LE1LF_---0LG_0RA0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_16 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0RG_0LE---_1LD1LF_0RA1LF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_17 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LG_1LE---_0LD0LF_0RA1RD_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_18 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LG_1LE---_0LD1LF_0RA1LF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_19 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LG_1LE---_0LD1RF_0RA1LF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_20 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RG_0LE---_0RF1LE_0LC1RB_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_21 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RG_0LE---_1LD1LF_0RA1LF_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_22 : ~halts (TM_from_str "1RB1RB_0RC0RF_0LD---_1LD1LE_0RA0LD_1RG1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_23 : ~halts (TM_from_str "1RB1RB_0RC1LB_1LD0RE_1LA0LG_1RF1RE_1RC1LF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_060_24 : ~halts (TM_from_str "1RB1RB_0RC1RB_1RD0LA_1LE1LD_0RG0LF_0LD0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
