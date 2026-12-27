(* IND7_063.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 63) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_063_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0RF_1LE1LF_0LD0LA_1LC0LG_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD1LD_1LE1RA_0LF---_1LF1LG_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD1RF_1RE0RA_1LE1LF_0LB0RG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_03 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0LB_1LG1RA_0LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_04 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0RC_0LG0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_05 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0RC_0LG0LC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_06 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0RC_0LG1LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_07 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0RC_0LG1RB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_08 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF0RC_0LG1RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_09 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF1LC_1LG1RA_0LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_10 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_0RF1RG_0LG0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_11 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0LG_0LE0LB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_12 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0LG_0LE0LC_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_13 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0LG_0LE1LB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_14 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0LG_0LE1RB_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_15 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0LG_0LE1RC_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_16 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0RC_0LG0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_17 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0RC_0LG0LC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_18 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0RC_0LG1LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_19 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0RC_0LG1RB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_20 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF0RC_0LG1RC_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_21 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF1RE_0LG0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_22 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF1RG_0LE0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_23 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LC1RA_0RE0RD_1LF1RG_0LG0LB_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_063_24 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LC1RA_0RE0RD_1LF0LB_0LG1LB_1LE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
