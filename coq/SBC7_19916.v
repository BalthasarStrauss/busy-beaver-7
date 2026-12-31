(* SBC7_19916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC1LB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC1RB_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC1LB_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC1RB_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC1LB_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC1RB_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_03 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RC_0LC1LB_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LC_0RC1RB_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RG_0LA1RG_0LC1LB_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LG_0RA1LG_0RC1RB_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE0LG_0LA1RC_0LG0LB_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE0RG_0RA1LC_0RG0RB_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA0RF_0LG0LB_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA0LF_0RG0RB_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19916_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1LE1RC_0LA0RF_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1RE1LC_0RA0LF_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1LE1RC_0LA0RF_0LG0LB_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1RE1LC_0RA0LF_0RG0RB_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19916_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1LE1RC_0LA1RC_0LG0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1RE1LC_0RA1LC_0RG0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_19916_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA1LC_0LE0LC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19916_12 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LD_0LA1RE_0RF0RC_0LC0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RD_0RA1LE_0LF0LC_0RC0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19916_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LA_0RE0RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RA_0LE0LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19916_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LG_1LG0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RG_1RG0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
