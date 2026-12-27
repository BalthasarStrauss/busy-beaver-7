(* IND7_059.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 59) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_059_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE---_0LF1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE---_0LF1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE0LF_0LD1LG_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE1LF_0LF---_1LG0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE1LF_0LF---_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1RE1LF_0LF---_1RG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RD_0LE1RA_---1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RD_0LE1RA_---1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RG_0LD1LE_1LF0LD_0RC0RD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RG_0LD1LE_1RF0LD_0RC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_10 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LD1RC_0RF0LE_0RB1LE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_11 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD1LC_0LE0RA_---1LF_1LG0LE_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_12 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD1LC_0LE0RA_---1LF_1RG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_13 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB1RC_---0LE_1LF1LE_0RG0RC_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_14 : ~halts (TM_from_str "1RB1RA_1RC1LE_0RD1LC_1LA0RA_0RG0LF_---0LB_1RA1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_15 : ~halts (TM_from_str "1RB1RA_1RC1LE_0RD1LC_1LE0RF_0LC0LG_0LB1RA_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_16 : ~halts (TM_from_str "1RB1RA_1RC1LE_1LD1LC_0RA1LE_1LG0RF_0RB1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_17 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LE0RA_1LG0LF_---0LB_0RD0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_18 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LE0RA_1LG0LF_---0LB_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_19 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LE0RA_1RG0LF_---0LB_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_20 : ~halts (TM_from_str "1RB1RA_1RC1LF_0RD1LC_1RE0RA_1LB1RD_1LF0LG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_21 : ~halts (TM_from_str "1RB1RA_1RC1LG_0RD0RA_1LD0LE_---0LF_0RA0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_22 : ~halts (TM_from_str "1RB1RA_1RC1LG_0RD0RA_1LD0LE_---0LF_1LG0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_23 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF0LE_---1LD_0RC0RE_1RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_059_24 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF0LE_---1LD_0RC1LF_0RG1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
