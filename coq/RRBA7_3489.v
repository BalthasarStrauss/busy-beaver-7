(* RRBA7_3489.v — 5 machine-checked BB(7) RRBA proofs (shard 3489) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3489_00 : ~halts (TM_from_str "1RB0RD_1LB0RC_0LG1LD_0LE---_1LF1RG_1RB0LC_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3489_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LB_1RD1RG_1RA0LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3489_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_0LE---_1LA1LA_0LA0LE_1RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3489_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RE_1RE0LD_0LF---_1RA1LF_1LF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3489_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1LE1LB_0RD0RB_0RA0LC_0RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
