(* IND7_020.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 20) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_020_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LE0LD_1LB0LE_1LF1LE_0RA1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1RD_1RE1LD_1RA0LF_0RE1LE_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1RD_1RE1LD_1RA0LF_0RF1LE_1RB0RC") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_03 : ~halts (TM_from_str "1RB0RG_1RC0LG_0RD0LE_1LB0RA_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_04 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RA_1LE1LD_1LF1RE_0RC0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_05 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD1LC_1LD1LE_0RF1LA_1LB1RE_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_06 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RC_0LE0RC_1LE1LF_0RA1LB_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_07 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RG_0LF0LE_---1LD_0RA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_08 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RG_1LF0LE_---1LD_0RA0RE_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_09 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RG_1LF0LE_---1LD_0RA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_10 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RG_1RF0LE_---1LD_0RA1LF_1RB1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_11 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1LC_0RE1LF_1LF1RE_0LC1LA_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_12 : ~halts (TM_from_str "1RB0RG_1RC1RB_0RD0LE_1LB0RA_1LF1LE_1LC1RF_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_13 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_1LE1LD_1LF1RE_0RC0LD_---1RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_14 : ~halts (TM_from_str "1RB1LA_0LC0RG_---1RD_1LD0LE_1LF0LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_15 : ~halts (TM_from_str "1RB1LA_0LC0RG_---1RD_1LD0LE_1LF0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_16 : ~halts (TM_from_str "1RB1LA_0LC0RG_0RB0RD_1LE0RD_0LF---_1LC0LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_17 : ~halts (TM_from_str "1RB1LA_0LC0RG_0RB0RD_1LE1RB_0LF---_1LC0LD_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_18 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD0RC_0LE---_1LF0LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_19 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD0RC_0LE---_1LF0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_20 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD0RC_0LE---_1LF0LF_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_21 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF0LC_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_22 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF0LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_23 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF0RB_0RB0RC_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_020_24 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LD1RC_---0LE_1LF0RB_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
