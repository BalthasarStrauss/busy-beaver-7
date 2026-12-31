(* SBC7_15821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_00 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0RA_0LC0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_01 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0RA_0LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_1RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0RA_0LC0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0LA_0RC0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_1LG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RG0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LE_0LC0LF_1LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RE_0RC0RF_1RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15821_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF1LE_0RC0RG_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF1RE_0LC0LG_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_0LF0RG_0RA---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_0RF0LG_0LA---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_0LF0RG_1LG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_0RF0LG_1RG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_1LF0RG_0RB---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_1RF0LG_0LB---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_1LF0RG_0RG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_1RF0LG_0LG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_1LF0RG_1RC---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_1RF0LG_1LC---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15821_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1LE_1LF0RG_1RD---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1RE_1RF0LG_1LD---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
