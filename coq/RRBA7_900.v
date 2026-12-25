(* RRBA7_900.v — 5 machine-checked BB(7) RRBA proofs (shard 900) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_900_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LA_1LE0LC_1RC1LF_1LA---_0RF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_900_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1RE_1LB0LD_1RA1RF_1RG0RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_900_02 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_0RF1LC_1RD1LG_0LA0RG_1LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_900_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RG_1LE1RA_0LB1RF_0RD0LE_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_900_04 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
