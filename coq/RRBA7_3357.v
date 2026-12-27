(* RRBA7_3357.v — 5 machine-checked BB(7) RRBA proofs (shard 3357) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3357_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LF0LE_1LF0LD_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3357_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RD_0RF0RA_0RC0RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3357_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD0LB_0RE0LF_0LF1RF_0RA0RD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3357_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_1RD1LB_0RA0RB_0RF0LB_0RG1LC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3357_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LF_1RE0RA_1LA0LF_1LC0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
