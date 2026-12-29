(* RRBA7_3549.v — 5 machine-checked BB(7) RRBA proofs (shard 3549) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3549_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RG_1LE---_0LG0LF_1RB1LF_0RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3549_01 : ~halts (TM_from_str "1RB1LB_0LC0RC_0RF1RD_1LE---_0RA0LD_1RG0RA_1LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3549_02 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RE0LD_1LE---_1LF0LG_1RA1LE_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3549_03 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_0RE1LF_1RG1RA_1RA0LB_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3549_04 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_---1RE_1LF0RE_1RG1RF_0RE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
