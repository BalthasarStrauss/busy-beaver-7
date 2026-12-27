(* IND7_025.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 25) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_025_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LE1LC_0RB1LE_---1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0RB1LC_0RB0LG_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0RB1LC_0RB1LG_1RA1RF_---0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0RB1LC_0RB1LG_1RA1RF_---0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0RB1LC_0RB1LG_1RA1RF_---1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0RE0LG_0RB---_1RA1RF_0LB1RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_0LE1LC_0RF0RA_1RA1RF_---1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_1LE1LC_0RF---_1RA1RF_0RB0RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LG0LD_1LE1LC_0RF---_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE0LD_0LE1LC_0RB1LE_---1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RG0LD_1LE1LC_0RF---_1RA1RF_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0LF0RA_0RF1LG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_0RE1LG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_0RF1LG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_0RG---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1LE0RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1LE1RF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_17 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_0LD1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_0LD1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_19 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_1LE1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_1LE1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_21 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_1RF1LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RA1RF_1RF1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_025_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_0LE1LC_0RF0RA_1RE1RG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
