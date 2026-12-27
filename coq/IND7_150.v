(* IND7_150.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 150) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_150_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1LC_1LE1RD_1RF0LC_0LE1LA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_01 : ~halts (TM_from_str "1RB1RG_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1RA_0LF0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_02 : ~halts (TM_from_str "1RB1RG_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1RA_1RB0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_03 : ~halts (TM_from_str "1RB1RG_0LC1RB_1LF0LD_1LE1LD_1LC1RE_0RA---_1RF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_04 : ~halts (TM_from_str "1RB1RG_0LC1RB_1LF0LD_1LE1LD_1LC1RE_1RA1RA_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_05 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RA0LD_1LE1LD_1LF0RG_1LC1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_06 : ~halts (TM_from_str "1RB1RG_0LC1RB_1RG0LD_1RE1LE_1LF1LE_1LC1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_07 : ~halts (TM_from_str "1RB1RG_0LC1RC_---0LD_1LE1LD_1RF0RA_0LE1RA_1LC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LA_1LE1RD_1RG0LF_1LD1LF_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_09 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LE_1LE1RD_1RG0LF_1LD1LF_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_10 : ~halts (TM_from_str "1RB1RG_0RC0RC_0LD1LA_1RC0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_11 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LE_0LC1LA_1LF1LE_1LC1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_12 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE1LA_1LC1RE_1LE1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_13 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LD0LA_1LE1RD_1RA0LF_1LD1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_14 : ~halts (TM_from_str "1RB1RG_1LB0RC_0LD1LA_1RC0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_15 : ~halts (TM_from_str "1RB1RG_1LB1RC_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RC_1RF0LE_1LC1LE_0LD1LA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1RC_1RE0LB_---0RF_1RA1RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_18 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RE0LD_1LB1LD_0RA0RF_---1RE_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_21 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1LA_1RC0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_22 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RF0LE_1LC1LE_0LD1LA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_23 : ~halts (TM_from_str "1RB1RG_1RC1LC_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_150_24 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LC0LD_1RA0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
