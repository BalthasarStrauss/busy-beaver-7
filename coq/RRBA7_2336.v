(* RRBA7_2336.v — 5 machine-checked BB(7) RRBA proofs (shard 2336) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2336_00 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RE_0RA1LE_1LF0LD_1LA0LC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2336_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_1LE---_1LF0LG_1RB1LE_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2336_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LE_1RA1LE_0LC1LF_0RG0RD_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2336_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1LE1LC_0RF---_1RA1RG_0LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2336_04 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB1LD_0RF0RG_1RD0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
