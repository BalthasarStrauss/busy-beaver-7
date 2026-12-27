(* RRBA7_3366.v — 5 machine-checked BB(7) RRBA proofs (shard 3366) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3366_00 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0RG_1RB0LF_0LC1LE_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3366_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LG_1LA0RG_1RB0RG_1RB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3366_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0LB_1RG0LA_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3366_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LE0LD_1RF1LD_1RA0RF_1RE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3366_04 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LC_1LE1RF_1LC0LE_1RA1RG_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
