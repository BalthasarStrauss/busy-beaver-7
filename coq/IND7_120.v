(* IND7_120.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 120) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_120_00 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_01 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_02 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_1LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RA1LD_0LE0RF_0LC0LF_---1LB_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RE0LD_1LB1LD_1RA0RF_---1RE_0LB1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_05 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0LA_1RA0LE_1LF1LE_1LD1RF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_06 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0LA_1RA0LE_1LF1LE_1LD1RF_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_07 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RE_1LG0LE_0RA1LF_1LC1LD_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_08 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_0LA1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_09 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_10 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RC_1RA0LE_1LF1LE_1LD1RF_1LB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_11 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RC_1RG0LE_1LF1LE_1LD1RF_0LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_12 : ~halts (TM_from_str "1RB0RG_1RC0LG_0LC0LD_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_13 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LE_0RF1LC_1RB1LE_0RA1RF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_14 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LE_0RF1LC_1RB1LE_0RA1RF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_15 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LC0LD_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_16 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LD1LC_1LE1RE_1RD0RF_0LG1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_17 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LE1LD_1LC---_1RF0RD_0RF0RG_0RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_18 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD1LE_1RE0RF_1LB1RG_0RE1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_19 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1RC_0LE0RG_1LF1LE_1RA0LE_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_20 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1RC_0LE1LA_---0LF_1LG1LE_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_21 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1RC_0LE1RG_1LF1LE_1LA0LE_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_22 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LG0LD_1RE0LC_0RF---_1RF0RB_1RD0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_23 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LE0LD_0LC---_1RE0RF_0RG0LC_1RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_120_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RB1RD_1RF0LE_0LF1LD_1LG0RA_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
