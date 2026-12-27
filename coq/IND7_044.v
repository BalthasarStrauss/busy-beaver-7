(* IND7_044.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 44) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_044_00 : ~halts (TM_from_str "1RB1RA_1LC0LD_1LB1RC_1LE1LD_0RF1LG_0RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_1LB1RC_1LE1LD_0RF1RC_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_02 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RF1RD_1LB1RD_1LC1LE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_03 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD1RC_---1LB_1LF1LE_0RG0RC_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_04 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LD1RC_0RA0LE_1LF1LE_0LD1LG_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_05 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LD1RC_0RA1LE_---0LF_1LG1LF_0LD0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LE1RD_---0RB_0RA0LF_1LG1LF_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_07 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LE1RD_1RA0RB_---0LF_1LG1LF_1RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD1RC_---0LE_1LF1LE_1LA1LG_0LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LD1LB_0RA0LE_1LF---_1LF0LG_1RD0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LF0LD_0LE1LG_0RF0RA_1RE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LG1RD_0LF1LE_---0LD_0RG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RF0LD_0LE1LG_0RC0RA_1RE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RF0LD_0LE1LG_0RF0RA_1RE1LF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_14 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RG1RD_0LF1LE_---0LD_0RC0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RG1RD_0LF1LE_---0LD_0RG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_16 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD1RC_---0LE_1LF1LE_0RG1LB_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_17 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0LD_0LE1LC_0RF0RA_1RG---_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_18 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LG0LD_0LE1LC_0RF0RA_1RE1LF_1LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_19 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LG0LD_0LE1LC_0RF0RA_1RE1LF_1RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_20 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA0LD_1LE1LD_0RF1LC_---0RG_1RD1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1RA0LF_1RA1RE_1LG1LF_0RE0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1LC_1LE1RD_0RB0LC_---0RG_1RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_23 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD1RC_0RB0LE_1LC1LE_0RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_044_24 : ~halts (TM_from_str "1RB1RA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1LG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
