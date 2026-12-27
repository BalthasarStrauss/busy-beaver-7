(* IND7_112.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 112) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_112_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_1RA0LG_0RF1RA_0LG0LC_1LC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_01 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RC_0LE0RG_1LF1LE_0LA0LE_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_02 : ~halts (TM_from_str "1RB0RE_0RC0LA_1RD1RC_0LE1RG_1LF1LE_0LA0LE_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LC1LD_1RE0LF_---1RA_1LG1LF_1LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_0RD1RC_1LA0RG_1LF1LE_0LA0LE_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_05 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD0LA_1LA1RD_0LF1LE_1LD1LF_---1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_06 : ~halts (TM_from_str "1RB0RE_0RC1LB_1LD1LG_1RE---_1RF1RE_0LG1RA_0LE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_07 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD1RC_0LE0RG_1LF1LE_0LA0RB_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_08 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD1RC_0LB0RG_1LF1LE_0LA0LE_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_09 : ~halts (TM_from_str "1RB0RE_0RC1RC_0LD0LA_1LE---_1RB0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD0LA_1LE1RD_1RB0LF_1LD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_11 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD0LE_1LE1RD_1RB0LF_1LD1LF_---0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1LB1LC_0RG1RF_1LG1RE_0LC0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_13 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE0RD_---1LB_1RF1RE_0LB1LG_1RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_14 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LA1RD_---0LE_0RG1LC_1RA1LF_0RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_1RA0LB_1RG0RF_---1LD_0LD0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_16 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_1RA0LB_1RG0RF_---1LD_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_17 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_1RA0LB_1RG1RF_---0RE_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_18 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_1RE0LB_0LD1LF_1RA1RG_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA0LD_1LB1LD_---1RF_0RG0RE_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_20 : ~halts (TM_from_str "1RB0RE_1RC1RB_0LD1LC_1LF0LE_0RG1LD_1RA0LA_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_21 : ~halts (TM_from_str "1RB0RE_1RC1RB_0LD1LC_1LF0LE_0RG1LD_1RA1LB_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_22 : ~halts (TM_from_str "1RB0RF_0LC---_1RA0LD_1LE1LD_1LC1RE_0LB0RG_0RC1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_23 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE1LD_1LB1LC_1RB0RA_0RG---_1RG1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_112_24 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RE1LA_1RB1LB_0RA1RE_0RC1RG_1LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
