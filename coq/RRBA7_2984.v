(* RRBA7_2984.v — 5 machine-checked BB(7) RRBA proofs (shard 2984) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2984_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_0LE0RA_0RA0LE_1RA1RG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2984_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LB_1RE0RC_1RG1LA_0LC---_1RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2984_02 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RF1LD_0LE0LB_1LC1LB_0RG1RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2984_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA1LD_0LC0LF_1RA1RC_0LG1RF_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2984_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LD1RC_0LE1LD_0RA0RE_1RG1LC_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
