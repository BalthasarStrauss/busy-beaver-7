(* IND7_026.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 26) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_026_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RF0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RF1LB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_1RF0RA_1LF0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE0RF_0RF1LE_0LB0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0LF0LF_0RA0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0LF0LF_0RA1RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0LF1LE_0RF0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RE0RF_1LA1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RE0RF_1RA1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RE1LF_0RB1LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RE1LF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RF1LE_---0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RF1LE_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RF1LE_0RG0LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RF1LF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_0RF1RF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_1LF1LE_0RF0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_17 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_1RE0LF_0RA1RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1LE1LC_1RE0RF_1LD1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_19 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_0LE1LF_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_0LF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_21 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_0LF0RG_0RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_0LF1LE_0RA0RD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_1LE0LF_0RA1RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_026_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_1LF0RA_0RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
