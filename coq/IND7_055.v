(* IND7_055.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 55) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_055_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_0LF1RE_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_0RG0LF_0LC1RC_0RC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0RE_0LF1LE_---1LD_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0RE_0LF1LE_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG1LE_---0RF_---0LC_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_05 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG1LE_---0RF_1LD0LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_06 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG1LE_---1RF_0LC0LG_0RC0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_07 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RC0LE_---1LF_0LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RC1RE_---1LF_0LG0LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---0RF_0LC1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_10 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_---1LG_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_11 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0LG1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_12 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0LG1RF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_13 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RB1RG_1LG0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_14 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RC1LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RC1LG_0RG1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_16 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RF1LG_0RC1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_17 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RG1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RG1LF_0RA0LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_19 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_0RG1LF_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_20 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_---1LD_1LG1LF_0RG0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_21 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_0LD1LD_0RG1LF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_22 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_0LD1LD_0RG1LF_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_23 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_0RG1LD_1LE1LF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_055_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF0LE_1LG1LD_0RB0RE_0LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
