(* IND7_083.v — 7 machine-checked axiom-free BB(7) Inductive72 proofs (shard 83) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_083_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG0LE_---0LF_0RC1RC_0RC0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LF1LE_---0LD_0RG0RC_0RA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0RA_1LE1LF_---1RF_1LG0LD_0RC1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_03 : ~halts (TM_from_str "1RB1RD_1LB1LC_0RA0LB_---0RE_1RF1RE_0RB1LG_0RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_04 : ~halts (TM_from_str "1RB1RE_0RC1RA_0LD1LC_0RE1LE_1RF0RG_1LC0RA_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_05 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1RE_0RE0LC_0RF0RA_1LG1RE_0LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_083_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RG_1LF1LE_---0LD_0RC1LF_1RB1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
