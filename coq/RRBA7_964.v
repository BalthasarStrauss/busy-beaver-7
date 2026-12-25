(* RRBA7_964.v — 5 machine-checked BB(7) RRBA proofs (shard 964) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_964_00 : ~halts (TM_from_str "1RB0RE_1LC0LD_---1LD_1LA1RE_0RF1LG_1RA1RB_0LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_964_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG0LD_1LE0RF_1LA0RC_1RB1LE_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_964_02 : ~halts (TM_from_str "1RB0RC_1LA1LF_0RD0LC_1RE1RA_1LF0RG_0LC0LE_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_964_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LG_1LC0LF_1LD0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_964_04 : ~halts (TM_from_str "1RB1RA_0LB1LC_1LD1RE_0LE0LF_0RA0LC_0LE0LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
