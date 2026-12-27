(* RRBA7_2409.v — 5 machine-checked BB(7) RRBA proofs (shard 2409) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2409_00 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0LG_0LE0RF_0RF0LC_0RA1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2409_01 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RD_1LE1RG_1LF0LB_0RF0RA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2409_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RE_1LG0LC_1LF---_1RG0RD_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2409_03 : ~halts (TM_from_str "1RB0RD_0LC---_1LE1LD_1RA1RE_0RC1LF_0LG0LF_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2409_04 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RA_0LE0LC_1LB0LF_1LC1LE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
