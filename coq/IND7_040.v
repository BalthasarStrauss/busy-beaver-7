(* IND7_040.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 40) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_040_00 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0LE1RG_1LE1LF_0RD0LE_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_01 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE---_0RF0LA_1LF0LG_0RD1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_02 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE0LG_0LF1RC_1LF1LD_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_03 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE0LG_0LF1RC_1LF1LD_---1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_04 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE1LG_0LF1RC_1LF1LD_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_05 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE1RC_1LE0LF_0RC1LG_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_06 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE1RC_1LE0LF_1RC0LG_---0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_07 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_0RE1RC_1LE0LF_1RC1LG_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_08 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD0LE_0RF1LG_1LE1RC_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_09 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD0LE_0RF1LG_1RC---_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_10 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD0LE_0RF1LG_1RC0LC_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_11 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD0LE_0RF1LG_1RC1LD_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD0LE_0RF1LG_1RF0RA_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_13 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD1LE_0RF1LG_---1RC_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LD1LE_0RF1LG_1RC0LE_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LE---_0RF1RC_0RE0LG_1LG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_16 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LE1RC_1LD1LF_0RD0LG_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_17 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LE1RC_1LD1LF_0RD1LG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_18 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RA_1LE1RC_1LE1LF_0RD1LG_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_19 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RF_1LD0LE_0RF1LG_1RC1RA_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_20 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RG_0RE---_0RF0LA_1LF0LC_0LF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_21 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RG_1LD0LE_0RE1LF_1RC1LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_22 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD0RG_1LD0LE_0RF1LF_1RC1LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_23 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD1LE_1LD0LE_0RF0LG_1RF0RA_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_040_24 : ~halts (TM_from_str "1RB1RA_0RC1LB_0RD1LE_1LD0LE_0RF1LG_1RF0RA_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
