(* IND7_053.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 53) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_053_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RF1RG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG0RE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG0RE_0RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG0RE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG1LF_0RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG1LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_0RG1RG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1LA1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1LA1RG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1LG0RE_0RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1LG1LF_0RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1RC0LG_0RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1RC0LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1RC0LG_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1RF0LG_0RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_---1LD_1RF0LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0LG1LD_0LB---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0LG1LD_0RG---_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RD1LD_1LG---_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RD1LD_1LG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RD1LD_1RG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RE1LD_1LG---_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_053_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RE1LD_1LG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
