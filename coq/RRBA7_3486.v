(* RRBA7_3486.v — 5 machine-checked BB(7) RRBA proofs (shard 3486) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3486_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB0RF_1LE1LD_0LA1LC_---1RG_0LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3486_01 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD0LC_0LE0LA_1LF0RA_1RG---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3486_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF1LA_0RC0RF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3486_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA0RE_0LF0LG_1LC0LD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3486_04 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD1RA_0RC0LE_---1LF_0LG0LF_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
