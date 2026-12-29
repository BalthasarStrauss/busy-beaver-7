(* SBC7_1591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1591_00 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC0RE_1RF1LE_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1591_01 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_02 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_03 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_04 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_05 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_06 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_07 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_08 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_09 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1591_10 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1591_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1RD1LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_1591_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0LE1LB_0RC1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1591_13 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0LE1LC_1LC1RF_0LF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1591_14 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0LE1LC_1LC1RF_0RA1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.
