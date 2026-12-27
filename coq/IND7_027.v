(* IND7_027.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 27) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_027_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_1LF1RB_0RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_1RF0RA_0RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0LD_1RE1LC_1RF1RB_0RE1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_---0RD_0LE1LD_1LF1LC_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE0LC_0RE0RF_1LD1LG_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE0LC_0RF0RE_0RA0LA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE0LC_0RF1LE_0LG0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_0LE0LC_0RF1LE_1LG0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0LF0RC_0RF0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0LF1LE_0RF1RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF0RC_---0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF0RC_0RA0LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF1LE_---0RA_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF1LE_0RA0LE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1LD_1LE0LC_0RF1LE_0RA0LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_---1RD_1LF1LE_---0LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_16 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD1RC_1LF1LE_---0LD_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_17 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD1RD_1LF0LE_---0RB_0RB0RE_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_18 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD1RD_1LF0LE_---0RB_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_19 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LE0LD_0RC1LC_1LF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_20 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LE0LD_0RD1LC_1LF---_0RB1LF_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_21 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_0LE1LC_0RB0RA_0RE---_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_22 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_0LE1LC_0RF---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_23 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_0LE1LC_1RA---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_027_24 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LF0LD_0LE1LC_1RF---_0RA0RB_1RA1RG") c0.
Proof. solve_ind7_vm 3000%N. Qed.
