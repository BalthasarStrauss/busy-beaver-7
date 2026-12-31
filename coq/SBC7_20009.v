(* SBC7_20009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LF_0RD0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RF_0LD0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LG_1RB0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RG_1LB0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_1LE0LG_1LA0LF_0LC1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_1RE0RG_1RA0RF_0RC1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_1LE1LF_1LF0LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_1RE1RF_1RF0RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_1LE1LG_1LA0LF_0LC1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_1RE1RG_1RA0RF_0RC1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0RE1LG_0LC1LB_1LA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0LE1RG_0RC1RB_1RA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LA_0LC0LG_1RG---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE1RA_0RC0RG_1LG---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LA_0LF0LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE1RA_0RF0RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20009_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LA_1LC0LG_1LA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE1RA_1RC0RG_1RA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20009_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RB---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LB---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20009_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RB---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LB---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20009_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RD---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LD---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20009_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_1RB---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_1LB---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20009_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LC0LD_0RB---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RC0RD_0LB---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20009_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LC0LD_1LA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RC0RD_1RA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
