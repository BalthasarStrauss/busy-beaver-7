(* IND7_070.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 70) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_070_00 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD0LD_1LE1LD_0RF0LG_---0RG_1LC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LC_1LA1LD_1RA1LA_---0RG_1RE0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_0RA1LD_1LE1RA_0RB0RF_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD1LB_1LE1RE_1RA0LD_0RA0RE_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_0LE0RA_1LD---_1LG1RD_0LB0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_0LE0RA_1LD0LG_1LE1RD_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_0LG0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_0RA0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_0RA1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_0RA1RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_1LF1RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_1RB0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD1RC_1LE0RA_0LE0LB_1RB1RG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LB1RC_---0LE_1LF1LE_0RG0RC_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LC1LD_0RE0RD_1LF1RE_0LG0RB_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LC1LD_0RE0RD_1LF1RE_0LG0RB_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_0LE1LD_0RE1RA_0RB1RG_0LE0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_17 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_0LE1LD_0RE1RA_0RB1RG_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_18 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_0LE1LD_0RE1RA_0RB1RG_1RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_19 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_1LE1LD_0RA0LG_0RA1RF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_---0LD_1LE1LD_0RF0LG_0RA1RF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_21 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RE0LD_1LB1LD_1LD0RF_---0RG_1LE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_22 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RE0LD_1LB1LD_1RD0RF_---0RG_1LE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RF0LD_0LE1LD_0RB1RA_---0RG_1LE1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_070_24 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LD_1LE1LD_0RF1RB_---0RG_1LC1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
