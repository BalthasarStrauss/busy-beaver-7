(* IND7_028.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 28) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_028_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_1LE1LC_1LC---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_1LE1LC_1LC---_0RA0RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_1LE1LC_1LF---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF1RD_0RB1LE_---0LD_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF1RD_1RC1LE_---0LD_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF1RD_1RC1LE_---0LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA1RD_1LF1LE_---0LD_0LC0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA1RD_1LF1LE_---0LD_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA1RD_1LF1LE_---0LD_1RB0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA1RD_1LF1LE_---0LD_1RF0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB0LD_0LE1LC_0LF0RA_0RC---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB0LD_1LE1LC_0LF1LE_0RC---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1RD_0LF1LE_---0LD_0RB0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1RD_1LF1LE_---0LD_0RB0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1RD_1LF1LE_---0LD_0RF0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1RD_1LF1LE_---0LD_1LG0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RD1RD_1LF1LE_---0LD_0RB0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_17 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF0LD_0LE1LC_0RC0RA_1LA---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF0LD_0LE1LC_0RC0RA_1RA---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_19 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF0LD_0LE1LC_1RC0RA_1LD---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF0LD_1LE1LC_0LC1LE_0RB---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_21 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF1RD_1LF1LE_---0LD_0RA0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RF1RD_1LF1LE_---0LD_1RB0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RG1RD_0LF1LE_---0LD_0RC0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_028_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0RB0LF_0RF0RC_---1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
