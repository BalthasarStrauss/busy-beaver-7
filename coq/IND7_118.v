(* IND7_118.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 118) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_118_00 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA0LD_0LE1LE_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_01 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA0LD_0LE1RD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_02 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA0LD_0RE1LD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_03 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA0LD_0RE1LE_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_04 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA0LD_1LE1LD_1LF---_1LC1RF_0RC0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_05 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RA1LD_1RE0LF_1LD1RE_1LC1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_06 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RF0LD_1LE1LD_1LC1RE_---0RG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_07 : ~halts (TM_from_str "1RB0RG_0LC0LG_1RF0LD_1LE1LD_1LC1RE_---1LG_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_08 : ~halts (TM_from_str "1RB0RG_0LC0RC_0LD1LA_1LE1RD_1RA0LF_1LD1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_09 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LC_1LA0RE_1RE1RF_0LG1RA_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LA0LD_1LE1LD_0LB0LE_1RF1RA_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_11 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LF0LD_1LE1LC_0LF1RE_1RA0RE_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_12 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_13 : ~halts (TM_from_str "1RB0RG_0LC1LF_---0LD_1LE1LC_0LF1LE_1RA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_14 : ~halts (TM_from_str "1RB0RG_0LC1LF_---0LD_1LE1LC_1LA1LE_1RA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_15 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD1LC_0RB1LE_0RF0LD_---0LC_0LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_16 : ~halts (TM_from_str "1RB0RG_0LC1RB_---0LD_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_17 : ~halts (TM_from_str "1RB0RG_0LC1RB_0LD0RB_1LE1LD_1LF1RE_1RA0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_18 : ~halts (TM_from_str "1RB0RG_0LC1RB_0LD1RC_1RA0LE_1LF1LE_1LD1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_19 : ~halts (TM_from_str "1RB0RG_0LC1RB_0RF0LD_1LE1LD_1LC1RE_---1LG_1RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_20 : ~halts (TM_from_str "1RB0RG_0LC1RB_0RF0LD_1LE1LD_1LC1RE_1RA1LF_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_21 : ~halts (TM_from_str "1RB0RG_0LC1RB_0RF0LD_1LE1LD_1LC1RE_1RA1LF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_22 : ~halts (TM_from_str "1RB0RG_0LC1RB_0RF0LD_1LE1LD_1LF1RE_1RA0LD_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_23 : ~halts (TM_from_str "1RB0RG_0LC1RB_0RG0LD_1LE1LD_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_118_24 : ~halts (TM_from_str "1RB0RG_0LC1RB_1LF0LD_1LE1LD_1LC1RE_0LG---_0RG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
