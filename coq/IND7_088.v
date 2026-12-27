(* IND7_088.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 88) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_088_00 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1LC_1RG0LE_1LA1LF_1LA1LD_0RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_01 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RF_0LB0LE_1LA1LD_1RG0RB_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_02 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RC_0LG0LE_1LF1LE_1LD1RF_0RA0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD1LC_1LA1RA_1RF1RE_0RG0RC_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD1LC_1LA1RA_1RF1RE_0RG0RC_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_05 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD1LC_1LA1RA_1RF1RE_1RG0RC_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1RC_0LE1LD_1LA0LF_0RG1LE_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_07 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_0LE0LA_0RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_08 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_0LE0LA_0RD0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_09 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_0LE0LA_1LB0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_10 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_0LE1RD_0RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_11 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_0LE1RD_1LB0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_12 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RD_0LE0LA_0RA0LF_1LG1LF_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_13 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD1RG_0LB0LA_1LF1LE_1LB1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_14 : ~halts (TM_from_str "1RB0LA_1RC0RE_0LD1LC_1LA0LE_0RF1LD_---0RG_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1LC_1RE1LA_1RC0RF_---0RB_0LD0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_16 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0LF_1LE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_17 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0LF_1RE0RA_0LC1RE_1LG1LF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_18 : ~halts (TM_from_str "1RB0LB_0RC1LG_0RD0RE_1LE1LA_1RF1RE_0LA1LF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_19 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF0LD_1LE1LD_1LC1RE_0RB0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_20 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LE0RD_---1LB_1RF1RE_1RG1LF_0LA0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_21 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD1LC_1RE1RD_1RF1LE_0LA0RD_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_22 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LC_1LA0LE_0RF1LD_---0RG_1RC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_23 : ~halts (TM_from_str "1RB0LB_1LC1LB_1LD1RC_1RE0LB_---0RF_1RG1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_088_24 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE0LD_1LB1LD_1LG0RF_---1RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
