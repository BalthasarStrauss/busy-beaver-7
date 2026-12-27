(* RRBA7_2349.v — 5 machine-checked BB(7) RRBA proofs (shard 2349) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2349_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RA_1LE0LD_0LF1LD_0RB---_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2349_01 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE1LG_1LC1LB_0RA1RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2349_02 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RG_0LB1RF_0RD1LB_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2349_03 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RA0LD_1LE1RC_0LB0LF_0LC1LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2349_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0RG_1LA0LD_1RF0RB_1RG---_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
