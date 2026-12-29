(* RRBA7_3406.v — 5 machine-checked BB(7) RRBA proofs (shard 3406) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3406_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE0RD_0LB0RF_1LC0RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3406_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_1LD0RG_0RA0LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3406_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LA_1LA0LD_1LF---_0RA0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3406_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3406_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LD1RC_1LE1LD_0RB0RF_---1RG_0RF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
