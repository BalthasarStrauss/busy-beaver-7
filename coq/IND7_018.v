(* IND7_018.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 18) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_018_00 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0LA_1LD0LE_---1LA_0RG0LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_01 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LD_1LE1LD_0RA1RG_---1RA_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_02 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LC_1LE1RD_0RA0LC_---0RG_0LE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_03 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LC_1LE1RD_0RA0LC_---0RG_1RB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_04 : ~halts (TM_from_str "1RB0RG_0LC0LF_---1LD_0LE0LC_0RA1LE_1RA1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_05 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LD1RC_---0LE_1LF1LE_0RG1LB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1LE0LC_0RB0RC_1RA1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1LE0LC_0RB1LE_1RA1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_---1LD_1RE0LC_0RB1LE_1RA1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LD1LC_0RE1RA_1RF1RE_1LB1LA_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_10 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_0LE0RD_0LF1LE_0RG0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_11 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_0LE0RG_0LF1LE_1RC0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_12 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_0LE1RC_0LF1LE_0RG0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_13 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_0LE1RC_0LF1LE_1RC0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_14 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LC_0LE1RD_0RF0LC_0RA1RA_1RG1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_15 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RC_1LE0LE_1LF1LE_0RA1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_16 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RC_1RE0LE_1LF1LE_0RA1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_17 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1RA_1LD0LE_1LE0LF_0RB0LA_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_18 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1RA_1LD0LE_1LE0LF_0RB0LA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_19 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD0LA_0LE---_1LF1LE_0RG0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_20 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0LA_0LE---_0LF1LE_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_21 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RC_1LE0LE_1LF1LE_0RA1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_22 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RC_1RE0LE_1LF1LE_0RA1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_23 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0LA_0LE---_0LF1LE_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_018_24 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD0LA_1LE1LD_1LF1RE_0RA0LD_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
