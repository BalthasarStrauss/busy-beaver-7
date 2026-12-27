(* IND7_072.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 72) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_072_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LC_0RC0LE_1LF1LB_0RB---_1RD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_01 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD---_0LD1LE_0LF1LE_0RG1RA_1LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_02 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LC0LD_0RA0LF_1RA1RE_---0RC_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_03 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LC0LD_0RA1LF_1RA1RE_---1LC_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0LE_1LC---_0RA1LE_1LF1RA_0RB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_05 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1LC_1LA1RD_1LB1LF_0LB0RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_06 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1LE_1LA1RD_1LC1LF_0LB0RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1LF_1LA1RD_---0LC_1LC1LG_0LB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_08 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1LF_1LA1RD_1LB1LF_0LB0RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_09 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1RB_1LA1RD_1LB1LF_0LB0RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_10 : ~halts (TM_from_str "1RB1RG_0RC1LE_0RD1RD_1LA1RD_1LB1LF_0LB0RA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_11 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LD_1LF1RE_0LB0LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_12 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LD_1LF1RE_1LA0LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_13 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LD_1LF1RE_1LD0LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_14 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LD_1LF1RE_1RD0LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_15 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LD_1LF1RE_1RG0LD_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_16 : ~halts (TM_from_str "1RB1RG_0RC1RB_0RD0RA_1LE1LA_0LE0LF_1LB1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_17 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0LD_1LE1LD_0RG1RF_1LC1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RG_1LE1LD_1LF1RE_0RC0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_19 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_0RE0LE_1LF1LE_0RG1RC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_20 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1LC0LE_1LF1LE_0RG1RC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_21 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1LE0LF_0RG1RC_1LE1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_22 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1RC0LE_1LF1LE_0RG1LB_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_23 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1RC0LE_1LF1LE_0RG1RC_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_072_24 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RC_1RE0LF_0RG1RC_1LE1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
