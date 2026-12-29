(* RRBA7_3634.v — 5 machine-checked BB(7) RRBA proofs (shard 3634) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3634_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA0LD_1RE1LB_0RF---_0LA0RB_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3634_01 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1LG_1LG0LE_1RE0LF_1LD0LD_0RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3634_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA1LG_0RC1RE_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3634_03 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD1RB_0LE1RB_1LB1LF_0LG---_1LA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3634_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RF_1LE1LE_1LA0LD_0RE0RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
