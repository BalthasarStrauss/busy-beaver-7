(* IND7_041.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 41) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_041_00 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE0LE_1RC0LF_0RD0LG_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_01 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE0LF_---1LC_0RG1LD_1RG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_02 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE1LF_---1RC_1LF1LG_0RE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_03 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_0RE1LG_1RC0RF_1LF0LD_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_04 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LD0LE_0RF1LD_1RF0RG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_05 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LD0LE_0RF1LD_1RF1RG_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_06 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LE---_1LG1LF_1RG0LE_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_07 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LE0LF_---1LF_0RG1LD_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_08 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LE0LF_---1LF_1LG1LD_0RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_09 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1RE0LF_0RE1RC_1LE1LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_10 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1RE0LF_1LE1RC_1LE1LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_11 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1RE1LF_0RB1RC_1LF0LG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1RE1LF_0RB1RC_1RG0LG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_13 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1RE1LF_0RF1RC_---1LG_1LE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RE_1RE0LF_---1LF_0RG1LD_1RC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RG_0RE0LF_1RC1LC_0RE1LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RG_1LD0LE_0RF1LD_1RC1RA_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RG_1RE0LF_1RC1LF_0RE1LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_18 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD1LE_1LD0LE_0RF1LD_1RF0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_19 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD1LE_1RC0LE_0RF1LD_1RF0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_20 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD1RG_1LD0LE_0RF1LD_1RC0RA_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_21 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_0LE0RG_0RC1LF_1LF0LE_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_22 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_1LE0RA_---1LF_1RG0LG_0RC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_23 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_1LE1RC_---1LF_1LF1LG_0RD0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_041_24 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD1LF_1LE0RG_---0LC_0RD1LE_1LC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
