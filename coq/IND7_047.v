(* IND7_047.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 47) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_047_00 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1RG0LB_---1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_01 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1LC_1LE0RA_1RG1LF_---0LD_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_02 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA0LE_1LF1LE_0LD1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA0LE_1LF1LE_0RA1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_04 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA0LE_1LF1LE_1RB1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_05 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA1LE_---0LF_1LG1LF_0LD0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_06 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA1LE_---0LF_1LG1LF_0RA0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_07 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RC_0RA1LE_---0LF_1LG1LF_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_08 : ~halts (TM_from_str "1RB1RA_1RC0RA_0RD---_1LE0LB_0LF1LG_0LG1LF_1RD0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_09 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RC_0LE0RC_1LE1LF_0RA1LG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_10 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RC_0LE0RC_1LE1LF_0RA1LG_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_11 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RC_1LE0RC_0LF---_1LF1LG_0RA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_12 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RC_1LE0RC_0LF---_1LF1LG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_13 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_0RG0LA_1RF1RE_0RB1LF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RC_0RB0LE_1LC1LE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_15 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD1LC_1LE0RA_1LE0LF_---1LB_0RC0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_16 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD1LC_1LE0RA_1LE0LF_---1LB_0RC0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_0RE1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1LG1LF_0RD0LD_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1LG1LF_0RD0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1LG1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1RG1LF_0RD0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_1RG1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1RE_1LD1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_047_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1RE_1LD1LF_1LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
