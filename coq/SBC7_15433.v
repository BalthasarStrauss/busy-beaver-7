(* SBC7_15433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15433_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LF0RD_0LA0RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RF0LD_0RA0LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15433_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LF0RD_0LA1RG_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RF0LD_0RA1LG_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15433_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LF1LF_0LA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RF1RF_0RA0LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15433_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LF1LF_0LA0RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RF1RF_0RA0LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15433_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LG1LF_0LA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RG1RF_0RA0LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15433_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1LG1LF_0LA0RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1RG1RF_0RA0LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15433_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1RD1LF_0LA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1LD1RF_0RA0LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15433_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LB_1RD1LF_0LA1RG_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RB_1LD1RF_0RA1LG_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15433_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LB1LF_0LA0RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RB1RF_0RA0LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15433_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LB1LF_0LA0RG_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RB1RF_0RA0LG_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15433_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LB1LF_0LA0RG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RB1RF_0RA0LG_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15433_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LB1LF_0LA0RG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RB1RF_0RA0LG_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15433_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LB1LF_0LA0RG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RB1RF_0RA0LG_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_15433_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LG1LF_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RG1RF_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15433_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1LF_1LG1LF_0LA0RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1RF_1RG1RF_0RA0LG_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.
