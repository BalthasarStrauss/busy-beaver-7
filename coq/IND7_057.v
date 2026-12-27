(* IND7_057.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 57) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_057_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RE_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC0RE_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_---1LD_0RC1LF_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1LF0LE_0LC0RE_0RC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1RF0LE_---1LD_0RC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1RF0LE_---1LD_0RC1LF_0LA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1RF0LE_---1LD_0RC1LF_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1RF0LE_0LC0RE_0RC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_1RF1LE_1LF0LD_0RC0RD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1LG_0LF0LE_---1LD_0RG0RC_0RA1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1RF_0LE1LE_0RF0RC_0RA1LG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1RG_1LF0LE_---1LD_0RC0RG_1RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LD1LE_1LG0LF_---1LE_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LD1LE_1LG0LF_---1LE_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LD1LE_1LG0LF_---1RD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LD1LE_1RG0LF_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LD1LE_1RG0LF_---1RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE---_---1LF_1LG0LE_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE---_---1LF_1RG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE---_0LC1LF_1LG0LG_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE0RA_---1LF_1LG0LE_0RD0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE0RA_---1LF_1RG0LE_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_057_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LD_---1LF_1LG0RD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
