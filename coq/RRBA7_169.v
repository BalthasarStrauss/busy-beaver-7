(* RRBA7_169.v — 5 machine-checked BB(7) RRBA proofs (shard 169) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_169_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_1LE1LF_1RG1RC_0LC1LD_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_169_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE1RD_0RA1LE_1RA0LF_1LE1LC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_169_02 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1LC0RG_0RF1LD_1LC1RF_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_169_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1RB_1LE1RF_1LA1RC_0RB0RE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_169_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RD_1RE1RA_0LF---_0LA1LF_1RD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
