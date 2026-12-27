(* IND7_062.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 62) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_062_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RD1LF_1RE1RD_1RB1LC_0LG0RA_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_01 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0LG_1LF---_0LE1LG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_02 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0LG_1LF---_0LE1RG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_03 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0RB_0LF---_1LE1LG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_04 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0RB_0LF---_1LE1LG_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_05 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0RG_0LF---_1LE0RB_1LG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_06 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE0RG_0LF---_1LE1LB_1LG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_07 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE1LB_1LF---_0LE0LG_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_08 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE1LB_1LF---_0LE1LG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_09 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE1LB_1LF---_0LE1RG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_10 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_0RE1LG_1LF---_0LE1LB_1LG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_11 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RB_0LF---_0RG1LF_0LD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_12 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RB_0LF---_1LE0LG_0RA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_13 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RB_0LF---_1LE1LG_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_14 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RB_0LF---_1LE1LG_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_15 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RG_0LF---_1LE0RB_1LG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_16 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RC_1LE0RG_0LF---_1LE1LB_1LG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_17 : ~halts (TM_from_str "1RB1RC_1RC0RB_1RD1RA_0LE---_1LE1LF_0RA0RG_1LD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_18 : ~halts (TM_from_str "1RB1RD_0LC0LG_0RE0RD_1LB0RF_1RD1LE_1RE1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_19 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RA1LC_1RA1RE_---1RF_0RA1LG_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_20 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RA1LC_1RA1RE_---1RF_0RG1LG_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_21 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RA1LC_1RA1RE_---1RF_0RA1LG_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_22 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RA1LC_1RA1RE_---1RF_0RG1LG_1RB0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_23 : ~halts (TM_from_str "1RB1RD_0RC0LC_0RD1LF_1RE1RF_1LA1RC_1LB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_062_24 : ~halts (TM_from_str "1RB1RD_0RC0LC_0RD1LF_1RE1RF_1RF1RC_1LB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
