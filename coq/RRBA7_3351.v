(* RRBA7_3351.v — 5 machine-checked BB(7) RRBA proofs (shard 3351) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3351_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_0RE0LF_1RA1RE_1LG0LG_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3351_01 : ~halts (TM_from_str "1RB0RG_0LB0LC_1LD1LC_1LE0RF_1LF---_1RA1RB_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3351_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE0LF_1LA0RA_1RB---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3351_03 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RE0LD_1RE1LC_0LF0RA_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3351_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RE1LD_1RC1RF_0RA0RE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
