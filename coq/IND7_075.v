(* IND7_075.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 75) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_075_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RC_0LF0RE_0RA0RC_1LF1LE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_01 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RE_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_02 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_03 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_04 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RA_1RF0LE_---1LD_0RC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_05 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RA_1RF0LE_---1LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RE_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_08 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1RF0LE_---1LD_0RC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_09 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD0LE_0LE0RG_1LF1LE_1LC1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD0LE_1LD0LB_1LF1LE_0RG0RD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD0RF_0LE0RA_1LC1LE_1LD1LB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LB_0LF1RE_0RG0RC_1LE1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LE_1LC1RD_1LF1LE_0RG1RD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LF_0RG1RE_1LC1RE_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_15 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RG_1LE1RD_0RC0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_16 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_0RG1RE_0LC0RF_1LE0LB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_17 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_0RG1RE_1LF1RE_---0LC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_18 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_1LE1RD_0LF0LC_0RF0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_19 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_1LE1RD_0RF0LC_---0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_20 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_1LE1RD_0RF0LC_0RG0LE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_21 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LE_1LC1RD_1LF1LE_0RG1RD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_22 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0RG_1LE1RD_0RC0LF_1LD1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_23 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD1LD_1LE1RD_0RG0LF_0RC1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_075_24 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD---_1RF0RE_0RA1LC_0RD0LG_1RA1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
