(* RRBA7_3511.v — 5 machine-checked BB(7) RRBA proofs (shard 3511) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3511_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LF_0RE1LA_0LA0LA_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3511_01 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RF0RD_0LE---_0LC0LG_1RG0RA_1LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3511_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF0LD_1LE1LB_0LB0LG_0LD0RA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3511_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LF_1RF---_0RG0RD_0LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3511_04 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RA1RD_0LA0RF_1LB1RC_---0RG_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
