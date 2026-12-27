(* IND7_066.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 66) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_066_00 : ~halts (TM_from_str "1RB1RE_0LC---_0RD1LC_0LF1RA_0RF0RE_1LB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_01 : ~halts (TM_from_str "1RB1RE_0LC---_0RD1LC_0LF1RE_0RF0RE_1LB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_02 : ~halts (TM_from_str "1RB1RE_0LC---_1LB1LD_0RA1LD_0RF0RE_0RB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_03 : ~halts (TM_from_str "1RB1RE_0LC---_1LB1LD_0RA1LD_0RF0RE_1LB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_04 : ~halts (TM_from_str "1RB1RE_0LC---_1LB1LD_1LE1LD_0RF0RE_0RB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_05 : ~halts (TM_from_str "1RB1RE_0LC---_1LB1LD_1LE1LD_0RF0RE_1LB0RG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_06 : ~halts (TM_from_str "1RB1RE_0LC---_1LC1LD_0RA0LC_0RB0RF_1RG1RF_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_07 : ~halts (TM_from_str "1RB1RE_0LC---_1LC1LD_0RA0RG_0RF1RA_1RA0RF_1LB0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_08 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RD1LB_1RA1RC_1RF1RC_1LC0RG_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_09 : ~halts (TM_from_str "1RB1RE_0LC1RB_0RD0RC_0RE1LE_1LF0RA_0LG---_1LB1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_10 : ~halts (TM_from_str "1RB1RE_0RC---_0RD1LF_1LE1RD_0LF0RA_1LC0LG_0RC1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_11 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1LC_0RE1RD_1LG0RF_1RC1RA_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RC_1RE0LB_1LB1RA_0LG---_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RC_1RE0LE_1LB1RA_0LG---_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RC_1RE0RD_1LB1RA_0LG---_1LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_15 : ~halts (TM_from_str "1RB1RE_0RC1LB_0RD1LE_1LA0RG_1LF0RB_0LB1RA_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_16 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD0RF_1LE0LG_0RG1RC_1LA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_17 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD0RF_1LE0LG_1LE1RC_1LA1RF_---1LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_18 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_0LC---_0RF0RE_0RC1LG_1LG1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_19 : ~halts (TM_from_str "1RB1RE_0RC1LB_1RD0RE_1LE0RA_1LF1RA_0LB0LG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_20 : ~halts (TM_from_str "1RB1RE_0RC1LB_1RD0RE_1RE0RA_1LF1RA_0LB0LG_---0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_21 : ~halts (TM_from_str "1RB1RE_0RC1LD_0RD---_1LE1RD_0LF0RA_1LG0LB_0RD1LF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_22 : ~halts (TM_from_str "1RB1RE_0RC1LG_0RD1LF_1LE1RD_0LF0RA_1LC0LB_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_23 : ~halts (TM_from_str "1RB1RE_0RC1LG_0RD1LF_1LE1RD_0LF0RA_1LC0LB_---1RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_066_24 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LC1RD_1LA0RA_1RF1RE_0RD1LF_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.
