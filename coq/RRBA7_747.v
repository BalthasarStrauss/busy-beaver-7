(* RRBA7_747.v — 5 machine-checked BB(7) RRBA proofs (shard 747) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_747_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_1LE0RA_1LF0RC_1RB1LC_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_747_01 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE0LD_1RA0LG_1RF0RD_0LC---_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_747_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LA0LD_0RA0LG_0RF0LF_0LB0RD_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_747_03 : ~halts (TM_from_str "1RB0RG_0LC1LG_0LF1LD_0RE0LE_1LB1RA_0RG---_1LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_747_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_0RE1LE_1LF0LC_1LC---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
