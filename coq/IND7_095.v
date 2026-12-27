(* IND7_095.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 95) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_095_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA1LG_1LA1LE_1LF0RA_1LG---_1RE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_01 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RF1LA_0RG1RA_0LB0LE_0RC---_1RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RE1RD_1RC1RA_0LF1LA_0LG---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD1LC_1LF1RA_---1LD_1RF0RG_1RG0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0LB_1LA1RD_1LD1LE_---0RG_0RA1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1LD_1RA1RE_1LF1LC_---0LD_0RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_06 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RC1LD_0LB1LA_0LF0LE_1RG0RD_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_07 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_0LA1LD_1LF1LG_1RD1RF_0LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_08 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_0LA1LD_1LF1LG_1RD1RF_1LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RF_0LA1LD_1LF1LG_1RD1RF_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_0LE1LD_1LF1LD_0LA0RA_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_0LE1LD_1LF1RC_0LA0RA_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1LA0RC_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1LA1LA_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RG_1RC1LA_1LF1LE_0LA1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_15 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LC1LG_1RD1RF_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_16 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LC1LG_1RD1RF_1LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_17 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LF1LG_1RD1RF_0LE1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LF1LG_1RD1RF_1LC1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LF1LG_1RD1RF_1LF1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LD_1LF1LG_1RD1RF_1RG1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LE1LA_1LF1LD_1RG1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_22 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1RD1LA_1LF1LD_1RG1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_23 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0LE1LA_1LF1LD_1RG1RF_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_095_24 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_0LA0LF_1LD1LA_0LG1RE_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
