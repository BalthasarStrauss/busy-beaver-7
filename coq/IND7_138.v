(* IND7_138.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 138) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_138_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1LE0LC_0LF0LF_1RG0RD_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_01 : ~halts (TM_from_str "1RB1RA_0LC0RG_---0LD_1LE0RA_0LF1LE_1LA0RD_0RA0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_02 : ~halts (TM_from_str "1RB1RA_0LC0RG_---0LD_1LE1LE_0LF1LE_1LA0RD_0RA0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_03 : ~halts (TM_from_str "1RB1RA_0LC0RG_---0LD_1LE1LE_0LF1LE_1LA0RD_0RA1RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_04 : ~halts (TM_from_str "1RB1RA_0LC0RG_0RA1LD_1LE1LD_0LF0LC_1RC0RD_---0LE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_05 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LD1LC_0LE0LF_1RF0RC_0RA1LC_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_06 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LD1LC_0LE0LF_1RF0RC_0RA1RB_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LE0LD_1LB1LC_1RF1RD_0RG0RA_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_08 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LE0LD_1LB1LG_1RF1RD_0RF0RA_---0LD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LF0LD_1LE1LC_1LA---_1RC1RG_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LF0LD_1LE1LC_1LA---_1RG---_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LF0LD_1RE1LC_1LA0RC_1RG---_0RG0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LF0LD_1RE1LC_1LA1RA_1RG---_0RG0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_13 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RE0LD_1LA1LF_1RC---_1RG1LC_0RA0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_0RE0LD_1LA1LF_1RC0RG_1RE1LC_0RA---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_15 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LD0LD_1RE1LC_1RF0RG_0LB---_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_16 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE0LD_1LB1LC_1RF1LB_0RG0RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_17 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE0LD_1LB1LC_1RF1RB_0RG0RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_18 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA---_1RF0RG_0RF1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_19 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA---_1RG0RA_0RF0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_20 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA0RA_1RF0RG_0RE---") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_21 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA0RA_1RG---_0RE0RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_22 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA0RG_1RE---_0RE1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_23 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA0RG_1RE---_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_138_24 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LF0LD_1LE1LC_1LA0RG_1RE0RA_0RF---") c0.
Proof. solve_ind7_vm 3000%N. Qed.
