(* IND7_048.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 48) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_048_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1RE_1LD1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0LG1RE_1RF0LG_0RC1LF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0RC0RE_1LF1LG_0LE---_1LD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0RC0RE_1LF1LG_1RE---_1LD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LD1RE_1RF0LG_0RC1LF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1LG0LF_---0RC_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1LG0LF_---0RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1LG0LF_---1LE_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1LG0LF_---1LE_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1LG0LF_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1RG0LF_---0RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LE1RD_1RG0LF_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1LE_---0LF_0RC0RG_1LC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1RE_0RC0RG_1LE0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1RE_0RC1LE_1RE0LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_1LF1RE_0RC1LE_1RE0LG_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RG_1LF1LE_---0LD_0RC1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_0LE0RD_1LF---_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_0LE1LF_1LF---_1LG0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_0LE1LF_1LF---_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LD0LE_---1LF_1LG1LD_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LD0LE_---1LF_1LG1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LD0LE_---1LF_1RG1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LE1LF_0LD---_1LG0LG_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_048_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD0RA_1LE1LF_1RF---_1LG0LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
