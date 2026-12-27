(* RRBA7_2335.v — 5 machine-checked BB(7) RRBA proofs (shard 2335) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2335_00 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0LG_1LA0RG_---1LF_0RA1LG_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2335_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LE0LD_1RE0LC_1RF1RA_0RE1LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2335_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RD1LC_1RG0RF_1LE1RE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2335_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD---_1LF0LE_1RE1LD_1RA0LE_1RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2335_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1LD_1LC0LG_0LF---_1RA0LB_1RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
