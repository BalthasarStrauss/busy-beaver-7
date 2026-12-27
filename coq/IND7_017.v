(* IND7_017.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 17) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_017_00 : ~halts (TM_from_str "1RB0RF_1LB1LC_0RD1LE_1RA1RD_0LG1RF_1RC0LA_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LG1LD_1RE1RA_0RB1RF_---0RD_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_0LE0LC_1RF1RE_0LG1LF_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LC_0RA1LE_1RG1RF_1RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1LE1LD_0RF1LB_1RA1RF_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_---1LD_1LE0LC_0RA0RC_1RB1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_---1LD_1LE0LC_0RA1LE_1RB1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1RC_0RE0LB_---0RA_1RC1RG_1RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_08 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE0LD_1LB1RF_1LA0LG_0RA0RD_0LA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD1LC_1RA0LE_0RD1LD_0RG1RC_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD1LC_1RA0LE_0RD1LD_0RG1RC_---1LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD1LC_1RA0LE_0RD1LD_1RG1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD1LC_1RA0LE_0RE1LD_1RG1RC_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_---0LD_1LE1LD_0RF1LG_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_---1LD_0LE0LG_0RF0RB_1RA1RF_1LE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RA0LD_1LE1LD_1LC0LG_1RA1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RA0LD_1LE1LD_1LC1LG_1RA1RF_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RF0LD_0LE1LD_0RB0LG_1RA1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LA0LD_0LE1LD_1RC0LG_1RA1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RE0LD_0LE1LD_0RE1RA_1RG0LC_---0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RF0LD_0LE1LD_0RC0LG_1RA1RF_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD1LC_1RA0LE_0RD1LD_1RB0RG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_22 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD1LC_1RA0LE_0RE1LD_1RB0RG_---1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_23 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0LD_1LE1LD_0RA1RG_---1RA_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_017_24 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0LA_1LD0LE_---1LA_0RG0LC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
