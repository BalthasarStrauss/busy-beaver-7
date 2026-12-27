(* RRBA7_2981.v — 5 machine-checked BB(7) RRBA proofs (shard 2981) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2981_00 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LC0LC_1LF0RG_1LA0LD_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2981_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LE1LD_1LA0RG_1RF0LD_0RB0RE_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2981_02 : ~halts (TM_from_str "1RB0LB_0LC1RD_0RD1LB_0RE1LF_1RA1RC_1LA1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2981_03 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1LC_1RE1RD_0LF0LA_---1LB_1LF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2981_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LA_1LE1LG_1RB1LF_0RD---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
