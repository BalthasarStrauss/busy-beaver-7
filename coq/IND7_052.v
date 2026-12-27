(* IND7_052.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 52) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_052_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---0LF_0RC0RG_0LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0LG0LG_0RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0LG0LG_0RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0LG0RE_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0LG1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RB0LG_0RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RB0LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RB0LG_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RB1RG_1LG0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0LG_0RD1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_0LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_0RC0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC0RG_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LG_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1LG_0RG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RC1RG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RF1LG_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RF1LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_052_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RF1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
