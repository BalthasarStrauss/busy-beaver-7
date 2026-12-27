(* IND7_003.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 3) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_003_00 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_0LG1RG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_01 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_0RE1RG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_02 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_0RE1RG_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_03 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_0RE1RG_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_04 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_1RB1RG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_1RB1RG_0RE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_1RB1RG_0RF1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_07 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_1RB1RG_1LG1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_1RB1RG_1RB1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_09 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RE1LD_1LA1RD_---0RF_1LA1RG_1LD1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_10 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RE1LD_1LA1RD_---0RF_1LA1RG_1RD1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_11 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RE1RD_1LA1RD_0RG0RF_---1RE_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LF1RD_---1RE_0RB0RE_0RG1LD_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_13 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LG0RD_---0RE_1LF1RC_1LA1RF_0RC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_14 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RG1RD_---0RE_1RF0RD_0RB1RF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_15 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RG1RD_---0RE_1RF0RD_1RC1RF_1LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_16 : ~halts (TM_from_str "1RB0LB_1LC1LE_0RD1LB_1LC1RD_1LA0RF_0RG1RE_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_17 : ~halts (TM_from_str "1RB0LB_1LC1RA_0RE0LD_0LE1LD_0RB0RF_1LA1RG_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_18 : ~halts (TM_from_str "1RB0LB_1LC1RB_0RB1LD_1LC1LE_1LA0RF_0RG1RE_1RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_19 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_0LE0LC_1RF0RE_0RG---_1RA0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_20 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LC_0RE1RD_1LB0RF_1RC1RG_0RF1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_21 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LC_0RE1RD_1LB0RF_1RC1RG_1LG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_22 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LC_0RE1RD_1LB0RF_1RC1RG_1RC1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_23 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LC_0RB1LG_0RF1RE_1LB1RF_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_003_24 : ~halts (TM_from_str "1RB0LC_0LA1LF_1LD1LC_0RE1LG_1LB1RE_0RE1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
