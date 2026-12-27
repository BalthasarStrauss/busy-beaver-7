(* IND7_050.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 50) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_050_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG0RF_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG1LF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG1LF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_0RG1LF_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_1LG0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_1LG1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_1RD1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_1RG0RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_---1LD_1RG0RC_1LG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_0RB---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_0RB---_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_0RB0RC_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_0RB0RC_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_0RG---_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_1LA---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_1LE---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0LG1LD_1RE---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0RC1LD_0RB0LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0RC1LD_0RB0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_0RG1LD_0RE0RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_0RB0RC_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_0RE0RC_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_0RG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_1LE---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_050_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_0LF0LE_1LG1LD_1RA---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
