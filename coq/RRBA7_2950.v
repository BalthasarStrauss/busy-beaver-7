(* RRBA7_2950.v — 5 machine-checked BB(7) RRBA proofs (shard 2950) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2950_00 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RD_1RE0LB_0RF1LF_0LA0RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2950_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_0LC0LF_0LG---_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2950_02 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA1LC_1LD1RE_0LF0RD_---1RA_0LC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2950_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_1LE---_1LF0LG_1RA1LE_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2950_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LD_1LE0LC_1RA0LC_0RE1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
