(* SBC7_16598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16598_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_0RA---_1LG0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_0LA---_1RG0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16598_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LE1LF_1RB0LD_0LB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RE1RF_1LB0RD_0RB0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16598_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LE1LF_1RB0LD_0LB0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RG1RD_1RE1RF_1LB0RD_0RB0RE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16598_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LE1LF_0LB0LD_0LG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_1RE1RF_0RB0RD_0RG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16598_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LF0LF_0RG0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RF0RF_0LG0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF0LD_1LE1LB_1LC0LF_0LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF0RD_1RE1RB_1RC0RF_0RG1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE1LB_1LF0LG_1RA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE1RB_1RF0RG_1LA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0RE1LG_0LC1LB_1LG0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0LE1RG_0RC1RB_1RG0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LA_0LC0LG_0RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE1RA_0RC0RG_0LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16598_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RB---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LB---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16598_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RB---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LB---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1LE1LA_0RD0LF_0LC1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG0RD_1RE1RA_0LD0RF_0RC1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16598_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LA_0LF0LG_0LC---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RA_0RF0RG_0RC---_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LB_0LF0LG_0LC---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RB_0RF0RG_0RC---_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16598_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_1LE1LA_0LF0LG_1LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_1RE1RA_0RF0RG_1RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
