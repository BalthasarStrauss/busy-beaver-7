(* RRBA7_2977.v — 5 machine-checked BB(7) RRBA proofs (shard 2977) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2977_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LA_0LA1LE_0LF0LC_0LG0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2977_01 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_1RB0LA_1RF1RE_1LC0RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2977_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD0LB_0RA0RG_1RF1LE_1LE0RD_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2977_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RB0LD_1LE0LD_0LC0RE_1RA0RG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2977_04 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RC_0LG0LE_0RB0RF_0LD---_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
