(* IND7_061.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 61) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_061_00 : ~halts (TM_from_str "1RB1RB_0RC1RB_1RD0LA_1LE1LD_0RG0LF_0LD1LG_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_---1LD_0LE0LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1LE1LC_0RB0RA_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_03 : ~halts (TM_from_str "1RB1RB_1LC1RA_0RE0LD_0LE1LD_0RB0RF_1LA1RG_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_04 : ~halts (TM_from_str "1RB1RC_0LC0LE_1LG0RD_1RE1RA_1LF1LE_0RC1RF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_05 : ~halts (TM_from_str "1RB1RC_0LC0RB_1LF1RD_0RE1LA_0RC0RD_0LG---_1LG1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1RA_1LF1LE_0LG1RF_0RB0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_07 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD0RA_1LE---_0LF0RF_0RB1RF_0LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_08 : ~halts (TM_from_str "1RB1RC_0RC1LB_0RD0RF_1LD1LE_0RA1LG_1RB1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_09 : ~halts (TM_from_str "1RB1RC_0RC1LB_0RD0RG_0LE---_1LE1LF_0RA0LE_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_10 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD0RE_1LB0LG_1RF1RE_1RC1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_11 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD0RE_1RB0LG_1RF1RE_1RC1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_12 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD0RF_1LD1LE_0RA0LG_1RA1RF_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_13 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LA0LE_1LB1LE_---1LG_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_14 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1RA0LE_1LB1LE_---1LG_0RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_15 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0RE_1LE0RA_---1LF_0LG1LF_0RG1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_16 : ~halts (TM_from_str "1RB1RC_0RC1RA_1RD0RG_1LE0RA_0LF1LE_0RF1LC_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_17 : ~halts (TM_from_str "1RB1RC_0RC1RB_0RD0RA_1LE1LA_0LF0LG_0LE---_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_18 : ~halts (TM_from_str "1RB1RC_0RC1RB_1RD0RA_1LE1LB_0LF0LE_---0LG_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_19 : ~halts (TM_from_str "1RB1RC_0RC1RB_1RD0RA_1LE1RB_0LF0LE_---0LG_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_20 : ~halts (TM_from_str "1RB1RC_0RC1RE_0RD0RG_1LA0LF_1LD0RD_1LB1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_21 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RA_1LE---_1LD1LB_0RG0RF_1LG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_22 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RA_1LE---_1LE1LB_0RG0RF_1LG0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_23 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RA_1LE1LF_0RC1LD_1LG0RB_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_061_24 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE1LD_---0LC_0RB1LE_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
