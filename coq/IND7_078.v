(* IND7_078.v — 15 machine-checked axiom-free BB(7) Inductive72 proofs (shard 78) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_078_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1RF1LE_---0LD_0LG0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_0LE1LF_---1LF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LD1RE_1LG0LF_---1LE_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0RF_1LG0LF_---1LD_0RC0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE0RF_1LG0LF_---1LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_05 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RA_1LF1LE_---0LD_0RC1LF_0RG1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_06 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RE_1LB0LG_1RF1RE_0RA1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_07 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_0LG0RE_1RF1RE_0RD1LF_0RB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1LB_---0RE_1RF1RE_1RG0LC_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_09 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RD1LC_1LG0RA_1RF1RE_1RD1LF_---1LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_1LC0LB_---0RA_1RG1RA_1RD1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_11 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0RA_1LE0LG_---0LF_0RG1LB_1RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD0LB_1LC0RE_1RA0RG_1RA1LE_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LF0LD_1RE---_1LA0LB_0RA1LG_0LF0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_078_14 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD---_0LB1RA_0RF1LE_1RE0RD_0LE1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.
