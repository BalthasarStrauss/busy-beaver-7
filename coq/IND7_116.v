(* IND7_116.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 116) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_116_00 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LG0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_01 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_02 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RF_0LE0LD_0LF1LE_0LG1RG_1RA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_03 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RC_0LD1LE_0LA0LG_1LE1LF_1LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_0RD1RC_1LA0RA_1LF1LE_1LG0LE_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_05 : ~halts (TM_from_str "1RB0RF_0RC1LC_1RD1RC_0LE0LA_---1LA_1LG0LF_0LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_06 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LC0LD_1LE1RD_1RF0LG_---1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_07 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LC1LD_1LE0LB_1RA0LG_---1RA_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_08 : ~halts (TM_from_str "1RB0RF_0RC1RC_0LD0LA_0LE---_1LF1RE_1RB0LG_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_09 : ~halts (TM_from_str "1RB0RF_0RC1RC_1RD1RC_0LE0LA_---1LA_1LG0LF_0LA1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_10 : ~halts (TM_from_str "1RB0RF_0RC1RE_1RD1RC_1LB0RG_0LA0LF_1LE1LF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_11 : ~halts (TM_from_str "1RB0RF_1LC---_0LG0LD_1LE1RD_1RA0LG_0RC1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_12 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1RA0LE_1LC1LE_1RG1RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0RE1LC_0LC0LE_0RE1RG_1LE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LC_1RE1LD_1RA1RG_---0RE_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_15 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_1RB1LE_1LD1LE_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_16 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_1RB1LE_1LD1RC_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_17 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA1LD_1RE0LD_1RB1RC_0RG---_1RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_19 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_20 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LE1LD_0LB0LG_1RA1LE_1RC1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_21 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1LD_0LE1LC_0LC0LG_1RD1RF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_22 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1RA0LE_1LC1LE_1RG1RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_23 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1LC_1LE1RD_1RA0LC_---1RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_116_24 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LC_1LE1RD_1RA0LC_---1RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
