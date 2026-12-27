(* RRBA7_2986.v — 5 machine-checked BB(7) RRBA proofs (shard 2986) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2986_00 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD1RC_0LA1RE_1LA0RC_0LG1LE_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2986_01 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0LF_1LE1RC_0LA---_0LG0RB_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2986_02 : ~halts (TM_from_str "1RB1RA_0LC0LE_1RE0LD_1LC1RG_---1LF_0LE1LG_0RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2986_03 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RA_---1LE_1LF0LE_0RA0RG_0RF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2986_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RB---_1RA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
