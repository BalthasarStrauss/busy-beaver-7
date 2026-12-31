(* SBC7_15437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE0LF_1LG0LF_0RE0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE0RF_1RG0RF_0LE0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15437_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LB_1LF0RD_0LA0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RB_1RF0LD_0RA0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15437_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LB_1LF1LF_0LA0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RB_1RF1RF_0RA0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15437_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LB_1LG0LF_0RE0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RB_1RG0RF_0LE0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15437_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LB_1LG1LF_0LA0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RB_1RG1RF_0RA0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15437_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LB_1RD1LF_0LA0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RB_1LD1RF_0RA0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15437_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LF_1LB1LF_0LA0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RF_1RB1RF_0RA0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LF_1LG0LF_0RE0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RF_1RG0RF_0LE0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15437_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LF_1LG1LF_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RF_1RG1RF_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LB1LF_0RD0LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RB1RF_0LD0RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LB1LF_0RD0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RB1RF_0LD0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15437_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LF0RD_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RF0LD_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LF0RD_0RD0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RF0LD_0LD0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15437_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LF1LF_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RF1RF_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15437_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LF1LF_0RD0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RF1RF_0LD0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.
