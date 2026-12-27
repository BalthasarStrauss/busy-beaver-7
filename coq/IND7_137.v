(* IND7_137.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 137) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_137_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RF_0RE0LE_---1LA_0RG1RF_0LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_01 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RF_1LB0LE_---1LA_0RG1RF_0LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_02 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RF_1RB0LE_---1LA_0RG1RF_0LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_03 : ~halts (TM_from_str "1RB1RA_0LC0LA_1RF0LD_1LE1LD_1LC1RE_0LA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_04 : ~halts (TM_from_str "1RB1RA_0LC0LA_1RF0LD_1LE1LD_1LC1RE_1RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_05 : ~halts (TM_from_str "1RB1RA_0LC0LE_---0LD_1LE1LG_1RF0RD_0RA1LB_1LE1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_06 : ~halts (TM_from_str "1RB1RA_0LC0LF_---0LD_1LE1LC_1LF1LE_1RG0RE_0RA1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_07 : ~halts (TM_from_str "1RB1RA_0LC0LF_0LF0LD_1LE1LF_1LC1LE_1RG0RE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_08 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RA0LD_1LE1LG_1LB1LE_1RC1RE_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_09 : ~halts (TM_from_str "1RB1RA_0LC0LG_---0LD_1LE1LC_1LF1LE_0LG0RA_1RG0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_10 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RD1LC_1RF0LE_1LB1LE_---0RA_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_11 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE1LC_1LB1LE_0RA---_0RB1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_12 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE1LC_1LB1LE_0RA---_1RF1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_13 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF0LD_1LE1LD_1LC1RE_0LA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_14 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RF0LD_1LE1LD_1LC1LE_0RA0RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_15 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RG0LD_0RE1LE_1LF1LC_1LB---_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_16 : ~halts (TM_from_str "1RB1RA_0LC0RE_1RG0LD_1RE1LF_1LA1LD_0LB0LF_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_17 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LE0LD_1LE0LG_1LA1LE_1LD0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_18 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1LD_1LE1LG_1RF0RC_---0LD_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_19 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1LD_1LE1LG_1RF0RC_---0LD_1RE1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_20 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LA1LD_1LE1LC_0LC0RC_0RG0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_21 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LA1LD_1LE1LC_0LC1LE_0RG0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_22 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD0LB_0LE1LD_1LA0RC_0RA0RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_23 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LC_0LE0RC_1RF1RE_0RG0LC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_137_24 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LC_0LE1LD_1RF1RE_0RG0LC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
