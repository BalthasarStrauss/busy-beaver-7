(* RRBA7_2956.v — 5 machine-checked BB(7) RRBA proofs (shard 2956) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2956_00 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LA0RD_0RF1RE_1LA1RA_1RG1RF_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2956_01 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RG_1RE1LA_0LA0RF_0LF0RE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2956_02 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RG_1RE1LC_0LF0RB_---1LG_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2956_03 : ~halts (TM_from_str "1RB1RA_0LC0LA_1LA1LD_1LC0LE_0LG1RF_1LE0RA_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2956_04 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RD0LC_0RE1RE_1LF1RA_0LA1LB_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
