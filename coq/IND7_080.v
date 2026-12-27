(* IND7_080.v — 15 machine-checked axiom-free BB(7) Inductive72 proofs (shard 80) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_080_00 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LC1LD_0RE0LC_---1RF_---0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_01 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RC0LD_0LE1LG_0RF0RA_1RE1LF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1LC_1LE0RA_1LG1LF_---0LB_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_03 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1LG1LB_---0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_0LE0LF_1LF---_1LG1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF1LE_1RG0LD_0RE---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG0LF_0RC0RE_0LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_0RB0LG_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_1RC0LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_0RB1LE_1LG0LD_---1RA_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1LG_0LF1LE_---0LD_0RG0RC_0RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_11 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF0LE_---1LD_0RC0RE_0RG1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_12 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RF_---1LE_0RC0LB_1RG1RF_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_13 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1LC0LE_1LF1LE_0RG1LB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_080_14 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RD0LB_1RA1RE_1RD---_1LA0RA_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
