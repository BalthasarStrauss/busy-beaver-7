(* SBC7_17772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17772_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_0RG1LF_0LE0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_0LG1RF_0RE0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17772_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RE_0RB0LF_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LE_0LB0RF_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17772_02 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RG---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LG---_0RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17772_03 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RG---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LG---_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17772_04 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17772_05 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17772_06 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17772_07 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE0RA_1LA1LF_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE0LA_1RA1RF_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17772_08 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1LF1LB_1LB---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1RF1RB_1RB---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17772_09 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1RC1LF_---1RC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1LC1RF_---1LC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17772_10 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LF1LD_1LA0RE_1RD0RE_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_1RF1RD_1RA0LE_1LD0LE_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17772_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LE---_1LF0LG_1LG0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RE---_1RF0RG_1RG0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17772_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1RE0LF_1LA0RE_0LG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1LE0RF_1RA0LE_0RG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17772_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_1RE0LF_1LA0RE_1LG0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_1LE0RF_1RA0LE_1RG0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17772_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
