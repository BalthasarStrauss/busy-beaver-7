(* RRBA7_424.v — 5 machine-checked BB(7) RRBA proofs (shard 424) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_424_00 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_1LE0LG_1RE1RF_0RG1RA_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_424_01 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LG1LD_1LE1RA_0LF0LC_0RG---_1LF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_424_02 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_1RE0LG_1RA0RF_1RG1RE_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_424_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LF_1LA0LF_1RG0LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_424_04 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LE_1RE0RF_1RD1RF_1LG1RA_0LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
