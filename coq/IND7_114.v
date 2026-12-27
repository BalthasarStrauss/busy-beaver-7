(* IND7_114.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 114) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_114_00 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_01 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_02 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_0RE1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_03 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_04 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_---1RA_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_05 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RA0LD_1LE1LD_1LC1RE_0RG1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_06 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RF0LD_1LE1LD_1LC1RE_---1LG_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_1RA0LE_1LC1LE_---1RA_0LB1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_1RA0LE_1LC1LE_---1RA_0LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LA0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_11 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE0LD_1LA1LG_0RA---_1RB1RF_1LA1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_12 : ~halts (TM_from_str "1RB0RF_0LC1LB_1RE0LD_1LA1LG_0RA---_1RB1RF_1LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_13 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LD1RC_1RF0LE_1LC1LE_1RG1RA_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_14 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LF0LD_1LE1LD_1LC1RE_1RA0RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_15 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LF0LD_1LE1LD_1LC1RE_1RA1RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_16 : ~halts (TM_from_str "1RB0RF_0LC1LF_1RA0LD_1LE1LD_1LC1RE_---0LG_0RC0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_17 : ~halts (TM_from_str "1RB0RF_0LC1LG_---0LD_1LE1LC_1LF1LE_1RB1RF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_18 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1RC_1RA0LE_1LC1LE_---1RA_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_19 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RA0LD_1LE1LD_1LC1RE_---1RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_20 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_0RB1LE_0RA0LD_0LB0RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_21 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_0RB1LE_0RA0LD_0LB1RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_0RB1LE_0RE0LD_0LB0RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_23 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RD1LC_0RB1LE_0RE0LD_0LB1RG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_114_24 : ~halts (TM_from_str "1RB0RF_0LC1RB_---0LD_1LE1RD_1RF0LG_---1RA_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
