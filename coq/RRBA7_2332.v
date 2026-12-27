(* RRBA7_2332.v — 5 machine-checked BB(7) RRBA proofs (shard 2332) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2332_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_0LE0LF_1RF1LG_0RA0LC_0LF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2332_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG1LD_1LA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2332_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RF_1RE0RA_1LC0LE_1LG1LE_0RD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2332_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LF_1LF0RG_1RB1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2332_04 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RG0RD_1LE---_0LF1LC_0RA1LG_0LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
