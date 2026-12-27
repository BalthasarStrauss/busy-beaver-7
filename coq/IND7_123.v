(* IND7_123.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 123) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_123_00 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD0LD_0LE0LG_1LF1LE_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RA0LD_0LE0LG_1LC1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_02 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE0LD_1LE0LG_1LB0RG_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_03 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE0LD_1LE0LG_1LB1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_04 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RF0LD_1LE0LG_1LC0RG_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_05 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RF0LD_1LE0LG_1LC1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_06 : ~halts (TM_from_str "1RB1LA_0LC0RG_---0LD_1LE1LC_1LF1LE_1LA1RA_0LF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_07 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LA0LD_1RE1LF_1RA1LC_---1LE_0RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_08 : ~halts (TM_from_str "1RB1LA_0LC0RG_1RF1LD_0LE0LD_1LB1LE_1LA---_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_09 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RD1RC_0RE1RF_0LF0RC_0LA1RG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_10 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0LD_1LE1LC_1LA---_0RF0RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_11 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0LD_1LE1LC_1LA0RG_0RE---_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_12 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0LD_1LE1LC_1RA---_0RF0RG_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_13 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0LD_1LE1LC_1RA0RG_0RE---_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_14 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RF0LD_1LE1LC_1RA0RG_0RE---_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_15 : ~halts (TM_from_str "1RB1LA_0LC1LD_1RG0LD_0LE0LB_1LF---_1RA1RF_0RG0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_16 : ~halts (TM_from_str "1RB1LA_0LC1LF_1RD1LB_0RE1RF_0LA0RC_1RG1RE_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_17 : ~halts (TM_from_str "1RB1LA_0RC0RC_1RD1RC_0LE1RG_1LF1LE_0LA0LE_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_18 : ~halts (TM_from_str "1RB1LA_0RC0RC_1RD1RC_0LE1RG_1LF1LE_1LA0LE_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_19 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD1LC_1RE1RD_0LF1LA_---0LG_1LC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_20 : ~halts (TM_from_str "1RB1LA_0RC0RE_0LD1RA_1RE0LF_1RC1RE_1LA1LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_21 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LC0LD_0LE0LG_1LF1LE_1RA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_22 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD0LG_1LE1LD_1LA1LC_1RE1RF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_23 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD1LA_1LE0LG_1LF1LE_1RC1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_123_24 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD0LA_1LE1RD_0RA0LF_1LD1LF_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.
