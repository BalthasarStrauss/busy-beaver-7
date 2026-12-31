(* SBC7_17963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17963_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG0RD_0LE---_1LF1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG0LD_0RE---_1RF1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17963_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1LD_1LE0RB_0RE1LF_0LC---_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1RD_1RE0LB_0LE1RF_0RC---_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17963_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1RD_0LE---_0RB1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1LD_0RE---_0LB1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17963_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1RD_0LE---_1LF1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1LD_0RE---_1RF1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17963_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1RD_0LE---_1RD1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1LD_0RE---_1LD1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17963_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RG1RD_0LE---_1RG1LF_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LG1LD_0RE---_1LG1RF_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LC0RD_0LE1RF_1RF1LG_0RG0LA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RC0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RD_0LE1RG_1RC1LF_1LD1LB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LD_0RE1LG_1LC1RF_1RD1RB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_08 : ~halts (TM_from_str "1RB0LD_0RC---_0RD---_0LE1RF_1RF1LG_0RG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD---_0RE1LF_1LF1RG_0LG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_09 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RD_0LE1RF_1RF1LG_0RG0LA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_10 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RD_0LE1RF_1LC1LG_0RG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD1LD_0RE1LF_1RC1RG_0LG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LB0RD_0LE1RF_1RF1LG_0RG0LA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RB0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LC0RD_0LF1RE_0RG0LA_1RE1LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RC0LD_0RF1LE_0LG0RA_1LE1RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_13 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17963_14 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RD_0LE1RF_1RB1LC_0RG0LA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LD_0RE1LF_1LB1RC_0LG0RA_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
