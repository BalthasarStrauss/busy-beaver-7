(* SBC7_17860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17860_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_1RA0LF_1LD0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_1LA0RF_1RD0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RA0LF_0LC1LB_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LA0RF_0RC1RB_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0LC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0RC_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RB_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17860_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17860_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RF0LF_0LC1LF_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LF0RF_0RC1RF_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_0LF0LC_1RE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_0RF0RC_1LE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17860_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RG_0LB0LG_0RB---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LG_0RB0RG_0LB---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17860_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RG_1RB0LF_1LD1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LG_1LB0RF_1RD1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
