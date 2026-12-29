(* RRBA7_3469.v — 5 machine-checked BB(7) RRBA proofs (shard 3469) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3469_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LE0LD_1LC1RF_1RE1RB_1LA---_1RB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3469_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0LC_0RB1LE_1RB0LC_1RG---_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3469_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LE_0RB0LC_1LA0LE_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3469_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_0LE---_1LF0LA_1RF1RG_1LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3469_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_0RA1LE_0LA1RF_0LC1RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
