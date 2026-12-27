(* IND7_022.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 22) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_022_00 : ~halts (TM_from_str "1RB1LA_1LC0LF_---0LD_0LE1LC_0RF0RA_0RG1RF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_01 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RF1RD_0RE0RD_1RC1RG_1LA---_1RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LA1LD_1RE0LF_---0RC_0LG1LF_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LF0LD_0RA1LC_1RA1RE_0LG0RB_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_0LE1LC_0RF0RA_0RG1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_0LE1LC_0RF0RA_0RG1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_0LE1LC_0RF0RA_1RE1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_0LE1LC_1LA0RA_1LD1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LE_0RB0RG_1RA1RF_0LA0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LE_0RB0RG_1RA1RF_0LA1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LE_0RB0RG_1RA1RF_0LA1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LG_0RB0RG_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LG_0RB0RG_1RA1RF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0LG_0RB1LE_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0RG_0RB0RG_1RA1RF_0LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_15 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0RG_0RB0RG_1RA1RF_0LB1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0RG_0RB1LE_1RA1RF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE0RG_0RB1RG_1RA1RF_0LB1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RA0LG_1RA1RF_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RA0LG_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RA0LG_1RA1RF_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_21 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RA1RG_1RA1RF_1LG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_22 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RB0LG_1RA1RF_0RD1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_23 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RB0RG_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_022_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1LE1LC_0RB0RG_1RA1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
