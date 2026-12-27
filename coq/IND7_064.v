(* IND7_064.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 64) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_064_00 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_---0RE_0RF1LE_1LB0RG_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_01 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_---0RE_1RF1RE_0RG1LF_0LA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_02 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_0LG0RE_1RF1RE_0RD1LF_1RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_03 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_0RG0RE_1RF1RE_0RD1LF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_04 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_1LG0RE_1RF1RE_0RD1LF_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_05 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1LG_0RB0RE_1RF1RE_0RD1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_06 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA1RE_1RG1RA_0RF0RE_1LF0LB_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_07 : ~halts (TM_from_str "1RB1RD_1LC---_0RD1RC_1LE0RG_0LE0LF_1LC1LF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_08 : ~halts (TM_from_str "1RB1RD_1LC---_0RD1RC_1LE0RG_0LE0LF_1LC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_09 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_0LE0RA_1LG0LF_0RG1LC_0RC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1RC_1LE0RG_0LB---_1LC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1RC_1LE0RG_0LB---_1LC1LF_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA1LC_1LB0RE_1RF1RE_1RD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_13 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE1RA_1LA0RD_1LE1LF_1LD1LG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_14 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF1RA_1RE0RD_1LB0RD_0LG---_1LG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_15 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF1RA_1RE0RD_1LB1LA_0LG---_1LG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RF_0LE0LB_0RG1RA_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RF_0LE0LB_1RG1RA_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_18 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RF_0LE0LB_1RG1RA_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_19 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RF_0LE0LB_1RG1RA_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_20 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_---0LB_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_21 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_0LA0LB_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_22 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_0LB0RE_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_23 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_0RA0LB_0LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_064_24 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_0RB0LB_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
