(* IND7_132.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 132) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_132_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LD1RC_1RG0LE_1LA1LE_---1RB_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_---0RD_1RE1RD_0LF1LE_1LA0LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LA1RC_1RB0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_03 : ~halts (TM_from_str "1RB1LD_1LC1LB_1LD1RC_1RE0LB_---0RF_1RG1RE_0LD0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_04 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1LD_1LA0LB_1LF1RE_1LD0RG_0LF1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_05 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1LD_1LA0LB_1LF1RE_1LD0RG_0LG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_06 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RG_1RB0LE_1LF1LE_0LD1RF_1RG1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1LC_1RE0LA_---0RF_1RG1RD_0LC1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_08 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0LG_1LE1LA_0RF---_1RF1RC_1RE0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_09 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0RE_1LB1LA_0LC0RF_0RG---_1RG0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RF_1LC1RB_1LF1LE_0LD0LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1RD0RG_0LE1RC_1LF1LE_1LA1LA_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RA_0LG0LA_1RF---_1RD1RE_0LF0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0LF_1RG0LE_1LA1LE_---1RB_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RC_1RG0LE_1LA1LE_---1RB_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_1RE0LD_1RC1RG_---0RE_0LA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0LG_1RB0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RC_1RB0LE_1LF1LE_1LD1RF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0LC_1LE1LA_0RF1LB_1RF1RC_1RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LD0RF_---0LE_0LG1LA_0RE1RF_0LA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LC_1RF0LA_1RG1RD_---0RE_0LC1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_0LE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_23 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_0RE0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_132_24 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1LF_0LF0LE_---1LA_1RG1LF_0RF0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
