(* RRBA7_816.v — 5 machine-checked BB(7) RRBA proofs (shard 816) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_816_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1LF_1LE1RA_1LA1LC_1RD0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_816_01 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_0LA0LC_0LF0RB_1LG---_1LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_816_02 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD---_1RA1LE_1LC0LB_1LC0RG_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_816_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD---_0LE0LC_0RF1RC_1RG1RG_0LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_816_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1LD---_0RG0RD_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
