(* RRBA7_949.v — 5 machine-checked BB(7) RRBA proofs (shard 949) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_949_00 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1LA0LE_0RB0LD_0RC1RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_949_01 : ~halts (TM_from_str "1RB0LB_1RC0RB_0RD---_1RE0LE_0LF1RA_1RC1LG_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_949_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_0RD0LB_1LC0RF_1RA0LF_0RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_949_03 : ~halts (TM_from_str "1RB1RE_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_949_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA1LE_0RE0LC_1RB0LB_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
