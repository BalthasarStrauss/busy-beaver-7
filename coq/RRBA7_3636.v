(* RRBA7_3636.v — 5 machine-checked BB(7) RRBA proofs (shard 3636) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3636_00 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LB1RD_1RG1LE_0LA0RA_0LD1LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3636_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1LE0LF_0LB0LC_1LE---_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3636_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1RA_0LF0RB_0RF0RA_0LC0LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3636_03 : ~halts (TM_from_str "1RB0LC_1LA1LC_0RD1RD_0LE0RF_1LA1LG_1RG---_0RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3636_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0LA_1LA0LD_1LF---_0RA0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
