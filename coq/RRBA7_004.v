(* RRBA7_004.v — 3 machine-checked BB(7) RRBA proofs (shard 4) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_004_00 : ~halts (TM_from_str "1RB1RE_0LC---_0RE1LD_0LC1LD_1RF1RG_1RD0RC_0RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_004_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_0LC1RA_1LF0RA_0RD1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_004_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LF_0LE0LD_1RE1LF_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
