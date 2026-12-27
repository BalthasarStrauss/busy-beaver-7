(* IND7_065.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 65) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_065_00 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_1LC0LB_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_01 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_1LD0LB_0LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_1RA0LB_0RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_1RB0LB_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_04 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RD1RC_1LE0RG_0LF---_1RC0LB_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_1RC1RA_1LG0RF_0RA1RE_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_1RC1RD_1LG0RF_0RA1RE_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RD0RA_1LE0RF_---0LB_1RG1RF_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LF1RA_1LB1RA_0RD0RB_---1LG_1LF1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_09 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LD_1LE0RG_0LE0LF_1LC1LF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_10 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RC_1LE0RG_0LE0LF_1LC1LF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_11 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RC_1LE0RG_0LE0LF_1LC1LF_1LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_12 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RC_1LE0RG_0LE0LF_1LC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_13 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RC_0LE0RA_1LG0LF_0RG1LC_0RC1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1RC_1LE0RG_0LB---_1LC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_15 : ~halts (TM_from_str "1RB1RD_1RC0LF_0RD1RC_1LE0RG_0LB---_1LC1LF_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_16 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RG_---1LE_1LF0LD_0RC0RD_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RG_---1LE_1LF0LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_18 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RG_---1LE_1RF0LD_0RC1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_19 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RB_1LG1RE_1LF0RC_---1LA_0LB0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_20 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RA_1LE0LB_0LF---_0LG1LF_0RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_21 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RA_1LE0LB_0LF---_1LG1LF_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_22 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RG_1LE0RA_0LF---_1LC1LF_0LC1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_23 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RG_1LE0RA_0LF---_1LC1LF_1LE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_065_24 : ~halts (TM_from_str "1RB1RD_1RC1RB_1RD1LC_1LE0RB_---0LF_1LG1LE_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
