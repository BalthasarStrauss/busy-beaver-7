(* IND7_068.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 68) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_068_00 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_0RF0RA_1LE1LG_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_0RF0RA_1LG---_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_02 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1LF0RA_0LG0LF_0LC0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1LF0RA_0RA0LG_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1LF0RA_0RA0LG_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_05 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1LF0RA_1LA0LG_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1LF0RA_1LA0LG_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1RF0RA_1LF0LG_0LF1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_08 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LC_0RE1RD_1RF0RA_1LG0LC_0LF0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_0RE1RD_1LF0RA_0LF0LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_10 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RC_0RE1RD_1LF0RA_0LF0LG_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LC_0RE1RD_1LF0RA_1RA0LG_---0LB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_12 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LC_0RE1RD_1RF0RA_1LF0LG_0LB---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_13 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LC_0RE1RD_1RF0RA_1LG---_0LB0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_14 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD1LC_1LA0RF_---1LB_1RG1RF_1RD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_15 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1LC_0RE1RD_1RF0RA_1LB---_0LB1LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_16 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1LC_0RE1RD_1RF0RA_1LB---_0LG0LC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_17 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1LC_0RE1RD_1RF0RA_1LB0LC_0LF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_18 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RC_0RE1RD_1LF0RA_0LB---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_19 : ~halts (TM_from_str "1RB1RE_1RC0LG_1RD1RC_0RE1RD_1LF0RA_0LB---_1LD1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_20 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LC1LD_0RE1LA_1LF0RA_0LG0LF_0LC---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_21 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LC_1LE1LC_0RF0RA_1RG0RA_1RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_22 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RG_1RA1LD_1RA1LF_0RC0LE_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_23 : ~halts (TM_from_str "1RB1RF_0LC---_1LB1LD_0RE1LD_1LE1RA_0RG0RF_0RB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_068_24 : ~halts (TM_from_str "1RB1RF_0LC---_1LB1LD_0RE1LD_1LE1RA_0RG0RF_1LB0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.
