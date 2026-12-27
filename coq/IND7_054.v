(* IND7_054.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 54) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_054_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RE1LD_1RG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RG1LD_1LE0RE_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_0RG1LD_1LE1LF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG1LD_0LE---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG1LD_0RB1RE_---0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG1LD_1LB---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG1LD_1RB---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1LG1LD_1RE---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1RF1LD_1LG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF0LE_1RF1LD_1RG---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LF1LE_---0LD_0RC0RG_1LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0LF_0RC1RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0LF_1RD1RC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC0LA_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC0LF_0RC1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC0LG_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC1LC_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC1LD_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0RF_0LC1RA_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---1RF_0LF1LD_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---1RF_0LF1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_0LF0RE_1LD---_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_054_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_0LF1RE_---1LD_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.
