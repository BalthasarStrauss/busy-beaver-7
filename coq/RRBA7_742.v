(* RRBA7_742.v — 5 machine-checked BB(7) RRBA proofs (shard 742) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_742_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LC1LD_0RA1LF_1RF0LC_1LD1RA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_742_01 : ~halts (TM_from_str "1RB1LB_0LC0LD_---1LD_1LE1RF_1LF0LG_0RG0LA_1RE1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_742_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LC_1LE0RA_0LB---_0LG0RG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_742_03 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RF_0LA1LE_1LD1LF_0RB1LB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_742_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LA_0LD0RB_0RF0LC_1RA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
