(* RRBA7_3407.v — 5 machine-checked BB(7) RRBA proofs (shard 3407) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3407_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LD1RA_1RC1LF_1LC1LE_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3407_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RC_1LE0RB_0RA0LD_0LE0LE_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3407_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_0RE1RA_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3407_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1LG_1LE0LD_0RE0RF_1RA1RF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3407_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1RE_1LE---_1LB0RE_0LF1LA_1LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
