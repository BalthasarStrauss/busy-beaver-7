(* SBC7_16433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16433_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LB_1RB1LA_0LG0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA0RB_1LB1RA_0RG0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16433_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LB_1RB1LA_0LG0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA0RB_1LB1RA_0RG0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16433_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA0LB_1RB1LA_1RA0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA0RB_1LB1RA_1LA0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16433_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1RE1LB_1RB1LA_0LD0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1LE1RB_1LB1RA_0RD0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16433_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1RD_0RB0LE_0LA1RD_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1LD_0LB0RE_0RA1LD_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16433_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LD_1LA0LE_1RB1LA_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RD_1RA0RE_1LB1RA_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16433_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LD_1RE---_1RB1LA_0LB0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RD_1LE---_1LB1RA_0RB0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16433_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LD_1RE---_1RB1LA_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RD_1LE---_1LB1RA_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16433_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA0RG_1RB0LA_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA0LG_1LB0RA_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16433_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA0RG_1RB0LE_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA0LG_1LB0RE_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16433_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE1LD_1LA1LG_1RC1RB_1RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE1RD_1RA1RG_1LC1LB_1LA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16433_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0RG0LC_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0LG0RC_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16433_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0RG0RF_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0LG0LF_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16433_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0RG1LE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0LG1RE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16433_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0RG1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0LG1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
