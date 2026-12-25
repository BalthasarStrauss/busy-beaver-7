(* RRBA7_1394.v — 5 machine-checked BB(7) RRBA proofs (shard 1394) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1394_00 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LC0LC_0RE0RA_0RG1LG_0LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1394_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RB1LC_1RA0LE_1LG1LA_1LE0RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1394_02 : ~halts (TM_from_str "1RB0LG_0LC1LD_---1LA_0RE1LD_0RF1RE_0LA0LF_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1394_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE1LD_1LB1LE_0RF0LC_1RF0RA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1394_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_0LD0RF_1LE1LD_1RC0LG_---0RG_0LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
