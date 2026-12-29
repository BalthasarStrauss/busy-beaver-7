(* RRBA7_3462.v — 5 machine-checked BB(7) RRBA proofs (shard 3462) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3462_00 : ~halts (TM_from_str "1RB0RF_0RC0LG_0RD1RA_1LE---_1LB1RE_1LG0RA_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3462_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1LF_1LA1LG_1RF---_1RB0LC_0RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3462_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1LF0LE_1LD1LG_0RA0RC_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3462_03 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RF_0LE0LF_0LF1LE_1RA0LG_0RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3462_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LC1LD_1RF1RE_1LA0LE_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
