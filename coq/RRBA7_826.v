(* RRBA7_826.v — 5 machine-checked BB(7) RRBA proofs (shard 826) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_826_00 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RE_0LG0LE_1RA0LF_1LD1RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_826_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF1RE_1LC0LD_0LC0LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_826_02 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1LE1RA_1RF0LE_1LC1LG_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_826_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RD0RC_0LF---_1LG0LF_0LC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_826_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LB_1RA1RB_0LC0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
