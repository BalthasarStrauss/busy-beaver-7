(* RRBA7_2971.v — 5 machine-checked BB(7) RRBA proofs (shard 2971) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2971_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LB_1RD0RG_1RA0LE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2971_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0LD_0LB0LG_1RB1LF_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2971_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LF_1LF0RG_1RB---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2971_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE1LC_1RF0RE_1RA0RG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2971_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG0LD_1LE0LD_0LF1LD_0RC---_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
