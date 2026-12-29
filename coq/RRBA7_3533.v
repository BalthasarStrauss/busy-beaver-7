(* RRBA7_3533.v — 5 machine-checked BB(7) RRBA proofs (shard 3533) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3533_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1LF_1LA1LG_1RF---_1RB0LC_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3533_01 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RA_1LE1LD_0RB1LF_0LD1LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3533_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD---_0RE0RA_1LF0RD_1LG0LB_1RG1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3533_03 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE1RG_1LB0LB_0RD0RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3533_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1LE0LD_0RE0RA_1RG1RE_1RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
