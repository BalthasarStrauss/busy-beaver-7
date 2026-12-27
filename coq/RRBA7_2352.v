(* RRBA7_2352.v — 5 machine-checked BB(7) RRBA proofs (shard 2352) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2352_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RD_0LB1RF_0RD1RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2352_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LC_1RB1RE_1RF1LC_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2352_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_---0LD_0LE0LA_1LF1LE_1LA1LB_1RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2352_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE0LG_0LB1LF_1RC---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2352_04 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LD0LB_0RB1RF_0RA1LG_1RD1LB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
