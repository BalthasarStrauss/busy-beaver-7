(* IND7_073.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 73) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_073_00 : ~halts (TM_from_str "1RB1RG_1LB1LC_0RD0RC_1LE1RE_0LF1RA_0LB---_0RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_01 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RC_1LE0RA_0LE0LF_1LC1LF_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_02 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RC_1LE0RA_0LE0LF_1LC1LF_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_03 : ~halts (TM_from_str "1RB1RG_1LC---_1RB1LD_0RE0LC_1LF1RF_1RA0LE_0RA0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_04 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LE1RD_0RF0RB_1LD1LE_---0RA_1RB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_05 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD1RC_1LE0RA_0LB---_1LC1LF_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_06 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD1RC_1LE0RA_0LB---_1LC1LF_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1LD_0RB1RF_0RE1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD0LD_1LE1RF_0RB1LC_1LE0RA_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_---0LB_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_---0LB_1LG1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_---0LB_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0LA0LB_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0LB0RE_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0LB0RE_1LG1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0LB0RE_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0LD0LB_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_17 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0RA0LB_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_18 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_0RB0LB_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1LB0LB_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_20 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1LC0LB_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_21 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1LG0LB_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1RB0LB_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1RB0LB_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_073_24 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1RC_1LE0RA_0LF---_1RC0LB_1RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
