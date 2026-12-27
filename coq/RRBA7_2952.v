(* RRBA7_2952.v — 5 machine-checked BB(7) RRBA proofs (shard 2952) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2952_00 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RC_1LA0LE_0RD0LF_0LC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2952_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RF_1RC0RG_0LE0RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2952_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_0RA0RE_0LA---_1RG1LF_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2952_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB1LD_0RD0LE_1LC---_1RA0LF_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2952_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD1LD_1LG1RE_1LF1RB_---1LB_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
