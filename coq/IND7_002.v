(* IND7_002.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 2) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_002_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0RB0LE_0LF1RA_1LF1LG_1LA0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0RB0LE_0LF1RA_1LF1LG_1LA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1LA0LE_0LG1RF_1RG0RF_1LG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1LB0LE_0LF1LE_0RC1RA_0RF1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RF_1LA0LE_1LG1LD_1RB1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_05 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RG_1LE0LF_0RB0LD_1LE0RB_0RD0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_06 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RG_1LE0LF_0RB0LD_1LE0RB_0RF0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_07 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LC_1LE0RB_0RA0LF_0LG1LE_0RE0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_08 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LC_1LE0RB_1LG0LF_1LA1LE_0RD0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_09 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LC_1LE0RB_1LG0LF_1LA1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_10 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LC_1LE0RB_1RG0LF_1LA1LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_11 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_0RA1LC_0RB0RF_1LE0LG_1LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_12 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_0RA1LC_0RB0RF_1RE0LG_1LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_13 : ~halts (TM_from_str "1RB0LB_0LC---_1LC1LD_0RE0RD_1LG1RF_1RD1RE_1LD0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_14 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LC1RD_1LA0RE_---1RF_1RG1RF_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_15 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LC1RD_1LA0RE_1RF1RE_0RD1LF_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_16 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD1LC_1LA0RF_1LE0LA_---1RG_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_17 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LA_0LE---_1LF1LE_0RB1LC_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_18 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0RF_1LE0RF_---1LA_1RG1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_19 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1LD_1LE0RG_---0LF_1LA1LF_1RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_20 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD1LC_1LB0RG_1LA1LF_---0LE_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_21 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1LC_1LE0RG_---0LF_1LA1LE_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_22 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE0RD_---1RE_1LA0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_23 : ~halts (TM_from_str "1RB0LB_1LC0RG_0RF1RD_---1RE_1RC0LA_1LA0RA_1LF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_002_24 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE0RF_0LA---_0LF1RG_0RA1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
