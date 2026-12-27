(* RRBA7_2948.v — 5 machine-checked BB(7) RRBA proofs (shard 2948) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2948_00 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LF_1RD1RE_1RA---_1LG1LB_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2948_01 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0RC0LE_0LF1LG_1RA0LC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2948_02 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RG_1RF1LE_1RA0LC_0RA---_0LG1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2948_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RE_1RE1LD_1RF0RA_---1RE_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2948_04 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA0RE_0LA1LD_0LA0RB_1LG---_0LD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
