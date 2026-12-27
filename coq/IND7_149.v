(* IND7_149.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 149) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_149_00 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RG0LD_1LE1LD_1RF1LC_---0RA_1LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_01 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD1LC_1LE1RD_1RF0LC_---0RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_02 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0LE_1RE0LD_1RA1LC_1RG---_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_03 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD1LF_0LE---_1LA1LE_1RG0LC_0LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_04 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1LE1LD_1LC1RE_0RG0RA_0LB0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_05 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1LE1LD_1LC1RE_0RG0RA_0LC1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_06 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1LE1LD_1LC1RE_0RG0RA_0LE0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LE0LD_0LC1LD_0RA0RB_0RG---_1RG1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD1RC_1RE0LB_---0RF_1RG1RE_0LD0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LD1RC_1RF0LE_1LC1LE_---0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RB1LC_---0RE_1RF1RE_0LG0LC_0LA1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD1RC_1RF0LE_1LC1LE_---0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_12 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RF0LC_1LG0RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RF0LC_1RG0RA_0LE0LA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RF0LC_1RG0RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_15 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1RC_1RF0LE_1LC1LE_---0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_1LE1RD_1RA0LC_---0RA_0LE1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_17 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RC_1RF0LE_1LC1LE_---0RA_0LD1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_18 : ~halts (TM_from_str "1RB1RG_0LB0LC_1LD1LF_1LE1LD_1LF1RE_1RG0LD_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_19 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RG0LE_1LF1LE_1LD1RF_1LC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_20 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RG0LE_1LF1LE_1LD1RF_1RC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_21 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF0LD_1LE1LD_1LC1RE_---1RA_0LF0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_22 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LA0LD_1RE1LB_1RF0RG_1LD1RD_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_23 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LF0LD_1LE1LD_1LC1RE_1RA1RA_---0RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_149_24 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1LC_1LE1RD_1RF0LC_0LB1LA_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
