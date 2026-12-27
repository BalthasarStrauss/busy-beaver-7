(* IND7_109.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 109) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_109_00 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1LF0LE_---1LD_0LA1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_01 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1LF0LE_---1LD_1LB0RE_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_02 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1LF0LE_---1LD_1LB1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_03 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1RF0LE_---1LD_0LA1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_04 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1LG_1RF0LE_---1LD_1LB1LF_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_05 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1RG_0RA1RE_0LF1LE_1RD1LF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_06 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LD1RG_1RE1LD_0RA1RF_0LD1LF_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_07 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1RB_1RC1LD_1RA0LF_0LG1LE_1LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD1RB_0LE1LG_0LF---_1LB1LF_1RA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_09 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD1RC_0LE1LD_1RG0LF_1LA1LE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_10 : ~halts (TM_from_str "1RB0RC_0LA1RC_1RD1RG_0LE1RE_---0LF_1LA1LF_1LE1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_11 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1LE1RE_1RF0LE_0LC0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_12 : ~halts (TM_from_str "1RB0RC_0LC0LE_0RF1LD_1LA1RG_1RA1LE_0RD1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_13 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LA0LG_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_14 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LA0LG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_15 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LA1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_16 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LC0LG_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_17 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LC0LG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_18 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RB0LD_1LE1LF_1LA1LD_1LC1LG_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_19 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LG1LD_1LA---_1RF1RE_0RB1LF_1LG0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_20 : ~halts (TM_from_str "1RB0RC_0LC1RB_---0LD_0RE1RF_1RA0LG_1LE1RF_1LF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_21 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1LB1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_22 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RF0LD_1LE1LD_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_23 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RB1LC_1RB1RE_1RA0LF_0LG1LE_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_109_24 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RA0LD_1RE0LF_1RA1LD_1LE1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
