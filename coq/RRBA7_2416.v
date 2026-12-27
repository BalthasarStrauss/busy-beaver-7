(* RRBA7_2416.v — 5 machine-checked BB(7) RRBA proofs (shard 2416) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2416_00 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RG_1LE1LF_1RB1LF_0LD0LD_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2416_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB0RF_1LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2416_02 : ~halts (TM_from_str "1RB0LB_1LC1LC_---0LD_1LE0LA_1RF0LG_1RG1RF_1LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2416_03 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LE0LD_1LB1LF_1RA1LG_1LC---_1RE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2416_04 : ~halts (TM_from_str "1RB0RE_0LC0LC_0RG1LD_1RA1LF_1RD1RC_1RB1LD_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
