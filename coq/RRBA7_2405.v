(* RRBA7_2405.v — 5 machine-checked BB(7) RRBA proofs (shard 2405) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2405_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RE0LF_1RA0RG_0LC0RE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2405_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LC_0RA0LF_1RA0LD_0LC0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2405_02 : ~halts (TM_from_str "1RB1LF_1RC1LG_1LD1RC_0LA1RE_0RC0LD_0LE0LB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2405_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RB_0RA1RF_1LG---_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2405_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LD_1RE0RG_1RF0RC_1RA0LE_0LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
