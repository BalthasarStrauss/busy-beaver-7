(* IND7_142.v — 25 machine-checked axiom-free BB(7) Inductive72 proofs (shard 142) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_142_00 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_0LF1LE_1RG1LF_1RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_01 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_0LF1LE_1RG1LF_1RF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_02 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_1LA1LE_0RA0LG_1RF0RE") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_03 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1LE1LC_1LA1LE_1RG1LF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_04 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_0RB0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_05 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_0RF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_06 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_1LA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_07 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_1LC0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_08 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_1RA0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_09 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_1RD0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_10 : ~halts (TM_from_str "1RB1RA_0LC1LF_---0LD_1RA1LE_0LF1LC_1RG1LF_1RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_11 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RE0LD_1LC0LG_0RE0RA_0LB1LF_---1RD") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_12 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RG0LD_1LE1LC_1LA---_0LB1LF_0RG0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_13 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1LE1LC_0LF1LE_1RA0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_14 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1LE1LC_0RF1LE_1RF1LA_1RE0LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_15 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1LE1LC_1LF1LE_1LG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_16 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1LE1LC_1LF1LE_1RB0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_17 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1LE1LC_1LF1LE_1RG0RA_1RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_18 : ~halts (TM_from_str "1RB1RA_0LC1LG_---0LD_1RE1LC_0LF0RA_1LA1LF_1RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_19 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LC0LD_1LE0RB_1LF---_1RF0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_20 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LC0LD_1LE0RB_1LF0RA_1RE---_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_21 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LC0LD_1LE1LC_1LF---_1RF0RA_0RF1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_22 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LC0LD_1LE1LC_1LF0RA_1RE---_0RE1LG") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_23 : ~halts (TM_from_str "1RB1RA_0LC1RB_1RF0LD_1LE1LD_1LC1RE_0LA0RG_---1RF") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_142_24 : ~halts (TM_from_str "1RB1RA_0LC1RE_---0LD_1LE1LC_0LF1LE_1RG1LF_1LF0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
