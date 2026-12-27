(* IND7_000.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 0) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_000_00 : ~halts (TM_from_str "1RB---_0LC1LB_1LA1RD_0RE1LG_0RC1RF_0RD0RF_1LG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_01 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1RD_1RC0LG_0RF1RF_1LA1RE_0RE1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1RD_1RC0LG_0RF1RF_1LA1RE_0RE1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_03 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0LB_0RE0RB_1RA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_04 : ~halts (TM_from_str "1RB---_0LC1LC_1LD0LB_0RE1LD_1RA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_05 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RE_1LD1LB_0LA0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LC0LD_0RA0LB_1RF1RE_1RC0RG_1RA0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_07 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RF_1LE0LG_0LD0LA_0RB0RF_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LC_0RC0LE_1LF1LB_0RF0RA_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE1LD_1LB0LF_0LC1LA_1LB1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_10 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0RE_0RE0LF_1LC1RG_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_11 : ~halts (TM_from_str "1RB---_0RC1LB_0LD0RG_0RE1LF_1RC1RA_1LF0LD_1RE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_12 : ~halts (TM_from_str "1RB---_0RC1LB_0LD1RF_1LE0RG_0LB0LA_0RD0RF_1LG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_13 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1RG_0RC0LF_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_14 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RG_0LE0RC_0RG0LF_0RA0LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_15 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LB1LE_1LG0RF_0RA1RE_0RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_16 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LB1LE_1LG0RF_0RA1RE_0RE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_17 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LB1LE_1LG0RF_0RA1RE_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_18 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LB1LE_1LG0RF_0RA1RE_1RE0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_19 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RC_0LB1LF_1LB1LD_1LE0RG_0RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_20 : ~halts (TM_from_str "1RB---_0RC1LG_1LC1RD_1LA0RE_1RF1RE_0RD1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_21 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RC_1LE1RF_0LB0LC_0RA0RD_1LB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_22 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RC_1LE1RF_0LB1LC_0RA0RD_1LB1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_23 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0LA_1LE1RG_0LE1LF_0LB1LF_0RA0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_000_24 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1LD_1LE1RF_0LA0LF_0RG1LC_0RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
