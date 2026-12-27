(* IND7_001.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 1) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_001_00 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RD_1LE1RC_1LA0LF_0LE1LG_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LE_0LC1RG_1LB0LF_0RD1LF_0RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_02 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RA_0RE1RE_0RF0LC_1LG1LF_0LF0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_03 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RA_1RE0LC_1LF0RG_0LG0LF_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_04 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1LC_0RE1RG_0RA0RF_1RF1RE_0LB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_05 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LB_---1RE_0LA0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_06 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LB_1RE0LC_0LA0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_07 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0RC_1RF1RE_1LG1RD_0LB0RA_0LB0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_08 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1LF_0LG0RE_1RF1RE_1RA0LD_0LB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_09 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1RD_0RE0RD_0RF0RB_0LG1LG_1LF0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_10 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1RD_0RE0RD_1LF0RB_0LG---_1LF0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_11 : ~halts (TM_from_str "1RB---_1LC0RB_0LF1RD_0RB0RE_1LA1RG_1LF1LE_0RD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1RD_1LA1RE_1RF0RE_1LB0RE_1LG1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1RD_1LA1RE_1RF0RE_1LB1LD_1LG1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_14 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1RD_1LA1RE_0RD0RE_0RF0LG_1LG1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_15 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_1LD1RE_0LB1RF_0RB0RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_16 : ~halts (TM_from_str "1RB---_1LC0RD_0RB1RC_1LE1RG_0LE0LF_1LC1LF_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_17 : ~halts (TM_from_str "1RB---_1LC0RF_0RB0LD_1LE1LD_0LC1RE_0RA0RG_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_18 : ~halts (TM_from_str "1RB---_1LC1LB_0RD1RC_0RE0RG_1LF0LE_0LF0LB_1RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_19 : ~halts (TM_from_str "1RB---_1LC1LB_0RD1RC_1LE0RF_0LE0LB_0LA1RG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_20 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RC_0RF1RE_0RA0RD_1LG0RE_0LG0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD1LC_0RE1RD_1LG0RF_1RA1RE_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_22 : ~halts (TM_from_str "1RB---_1LC1RD_0LA0LD_0RE1LG_0RF0RE_0RG1RF_0RB1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_23 : ~halts (TM_from_str "1RB---_1LC1RE_1LC1LD_0RB0LC_0LA0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_001_24 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LD_0RG1RE_1LF0RE_0LC1LA_1LG0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
