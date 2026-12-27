(* IND7_067.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 67) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_067_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LC1LD_0RE1RF_---1RA_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_01 : ~halts (TM_from_str "1RB1RE_1LB1LC_0RD0RC_0RF1RE_0LG1RA_1LE1LF_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_02 : ~halts (TM_from_str "1RB1RE_1LB1LC_0RD1RF_---1RE_1RC1RA_0RG0RF_1LG0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_03 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1LD_0RA1LD_0RF0RE_0RC0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_04 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1LD_0RA1LD_0RF0RE_1LC0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_05 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1RD_0RA1LD_0RF0RE_0RC0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_06 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1RD_0RA1LD_0RF0RE_1LC0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_07 : ~halts (TM_from_str "1RB1RE_1LC---_1LB1LD_0RA1RF_1RD1RA_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_08 : ~halts (TM_from_str "1RB1RE_1LC---_1LC1LD_0RA1RF_1RD1RA_0RG0RF_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_0RE1RD_1LF0RA_0LF0LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1RC_0RE1RD_1LF0RA_0LF0LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_11 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA0RD_---1LB_1LB0RF_1RG1RF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_12 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1RC_0RE1RD_1LF0RA_0LB---_0RB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_13 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1RC_0RE1RD_1LF0RA_0LB---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_14 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1RC_0RE1RD_1LF0RA_0LB---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_0RB1RF_0RG0LB_1LE0RD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_0RB1RF_0RG0LB_1LE0RD_1LD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_0RB1RF_0RG0LB_1LE0RD_1RD---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_18 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1LD_0RA1LD_0RB0RE_1LC---_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_19 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_0RA1LD_0RB0RE_1LC---_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LC1LD_0RA0LC_---0RF_0RB1LF_1RF1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_21 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA1LD_0RE1RD_1LF0RF_0LG1RA_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_22 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA1LD_0RE1RD_1LG0RF_---1RA_0LG0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RF0LD_0LE1LD_0RB1RG_---0RA_1LB1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_067_24 : ~halts (TM_from_str "1RB1RE_1RC---_0RD1LC_1LD1RA_0RF0RE_1LG1RF_0LF0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.
