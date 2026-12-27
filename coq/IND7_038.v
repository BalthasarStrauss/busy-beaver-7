(* IND7_038.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 38) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_038_00 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LG_0RE0RF_1RG---_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_01 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LG_0RE0RF_1RG---_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_02 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LG_0RF---_1RG0RF_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_03 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1LE1LG_0RF---_1RG0RF_1LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_04 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1RD1LE_0LF0RA_0RB0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_05 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LB1LC_1RD1LE_0LF0RA_0RC0LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_06 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LC0LA_1LE1LD_0RF0RC_1LA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_07 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LC0LA_1LE1LD_0RF0RC_1RA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_08 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD0LA_0LE0RE_1LF1LE_0RA0LG_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_09 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LB1LD_1LB0RA_1LF1LD_0RF0RG_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_10 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LB1LD_1LB0RA_1LF1LD_0RG---_1RD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_11 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LB1LD_1LB0RG_1LF1LD_0RD---_1RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_12 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0LB_1LB0RA_1LF1LD_0RF0RG_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_13 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0LB_1LB0RA_1LF1LD_0RG---_1RD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_14 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0LB_1LB0RG_1LF1LD_0RD---_1RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_15 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD1LD_1LB0RA_1LF1LD_0RF0RG_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_16 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD1LD_1LB0RA_1LF1LD_0RG---_1RD0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_17 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD1LD_1LB0RG_1LF1LD_0RD---_1RD1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_18 : ~halts (TM_from_str "1RB1RA_0RC0LF_0LD1LE_0RE---_1LB0RG_1LD1LE_1RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_19 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LB1LD_0RE0RA_1RD1LC_0LG1LD_0RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_20 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD1LE_1LC1LE_1LB0RA_1RC1LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD1LE_1LD1LE_1LB0RA_1RC1LG_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_22 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LC0LD_1LE1LD_0RA1LF_---0RG_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_23 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD0LE_1LC1RD_1LF1LE_0RA1LG_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_038_24 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD0LG_0LE---_1LF1LE_0RB1LC_0LA0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
