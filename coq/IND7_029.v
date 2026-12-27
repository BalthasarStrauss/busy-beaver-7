(* IND7_029.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 29) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_029_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0RC1LC_0LF---_0RA0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0RD1LC_0LF---_0RA0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0RD1LC_0LF---_0RA0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_1RE1LC_0LF---_0RA0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE1LC_0RB---_0RB0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE1LC_0RB---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE1LC_0RC0RA_0RB---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE1LC_1RC---_0RB0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_0LE1LC_1RC---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_0RD---_0RB0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_0RD---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_0RF---_0RB0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_1LF---_0RB0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_1LF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF0LD_1LE1LC_1RF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LF1RD_0LD1LE_---0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RE0LD_0RB1LC_0RB1LF_---1LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_17 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE0RF_0RC0RA_0LB---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RB---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_19 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RC---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RC0RA_0LB---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_21 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RC0RA_0RG---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RC0RA_1LE---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_0RC0RA_1RE---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_029_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RF0LD_0LE1LC_1RC---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
