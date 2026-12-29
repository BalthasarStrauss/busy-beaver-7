(* SBC7_1682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1682_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0LD_1LE0RC_0LC1LB_0RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0RD_1RE0LC_0RC1RB_0LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1682_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0LD_1LE0RC_0LC1LB_0RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LF0RD_1RE0LC_0RC1RB_0LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1682_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RF0LD_1LE1LC_0RD0RA_---1RA_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1682_03 : ~halts (TM_from_str "1RB0LB_1RC---_0LC0LD_1RG1LE_1LF0RF_0LD1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RC0RD_1LG1RE_1RF0LF_0RD1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1682_04 : ~halts (TM_from_str "1RB0LB_1RC---_0LC1LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1682_05 : ~halts (TM_from_str "1RB0LB_1RC---_0LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_1682_06 : ~halts (TM_from_str "1RB0LB_1RC---_0LD0LE_0LA1LC_1RF1LD_0RG1RC_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD0RE_0RA1RC_1LF1RD_0LG1LC_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1682_07 : ~halts (TM_from_str "1RB0LB_1RC---_0LD0LE_0LA1LC_1RF1LF_0RG1RC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD0RE_0RA1RC_1LF1RF_0LG1LC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1682_08 : ~halts (TM_from_str "1RB0LB_1RC---_0LD0LE_0RF1LC_1RD0LF_1LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD0RE_0LF1RC_1LD0RF_1RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1682_09 : ~halts (TM_from_str "1RB0LB_1RC---_0LD0LF_0LE1LD_1RE1RF_0RA0RG_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1682_10 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LE_0LA1LC_1RF0RE_0RG1RC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD1RE_0RA1RC_1LF0LE_0LG1LC_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_1682_11 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LE_0LA1LC_1RF0RE_1RG1RC_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0RD1RE_0RA1RC_1LF0LE_1LG1LC_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1682_12 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LG_0LE1LD_1RE1RF_0RA0RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1682_13 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RE_0LA1LD_1LD0RF_1RG0RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1682_14 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1RE_0LA1LD_1RC0RF_1RG0RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
