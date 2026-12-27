(* RRBA7_2929.v — 5 machine-checked BB(7) RRBA proofs (shard 2929) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2929_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RA_1RB1LB_0RF0LC_0RD0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2929_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE1LD_1RA0RB_1RD0LB_0RG---_1LB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2929_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_0LE1LG_1LF1RB_0LG0LC_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2929_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE0LD_0RE1RG_0LF1RA_1RA0LA_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2929_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1LG_1RE0LF_1LE0LF_1LC0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
