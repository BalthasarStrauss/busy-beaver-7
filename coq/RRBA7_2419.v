(* RRBA7_2419.v — 5 machine-checked BB(7) RRBA proofs (shard 2419) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2419_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0RD_0RB1RC_1LC1RF_1LB1RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2419_01 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0RG0LE_1LA0RB_0LD0LC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2419_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RG_0LE---_0RF1RF_0LA0RE_1RE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2419_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LC_0RE1LG_1LF1RE_1RA0LE_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2419_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LE_1LC1LF_1RC0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
