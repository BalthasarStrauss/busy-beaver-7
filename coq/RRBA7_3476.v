(* RRBA7_3476.v — 5 machine-checked BB(7) RRBA proofs (shard 3476) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3476_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1LE1LC_1RC0RB_0RA0LC_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3476_01 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0RB_0RG1LE_---0LF_1LA1LB_0LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3476_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LF_1LF0RF_1RB1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3476_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_0RD1LB_0RA0LE_1LF---_0LD0RC_1RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3476_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA1RD_1LE0LC_1RF0LD_---0RA_0LF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
