(* RRBA7_3529.v — 5 machine-checked BB(7) RRBA proofs (shard 3529) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3529_00 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LA1LD_0LE---_1LB0LB_1RG1RC_0LG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3529_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_0LE1LG_1LF0RA_0RB---_0LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3529_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD0LB_1RE0LB_1RF0RE_---0RA_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3529_03 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LA_0RG1LB_1RF0RE_0RD1RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3529_04 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RE_0LE0LG_1RA1LF_0LD0LB_1RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
