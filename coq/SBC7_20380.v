(* SBC7_20380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20380_00 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_1LE0LG_1LF0LA_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_1RE0RG_1RF0RA_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20380_01 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_1LE0LG_1LF1LB_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_1RE0RG_1RF1RB_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20380_02 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1RC_1RF1RE_1LF0LF_1LG1LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1LC_1LF1LE_1RF0RF_1RG1RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20380_03 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1RD_1LF0LE_1RC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20380_04 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1RD_1LF0RE_0LD0RF_1RA0LC_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20380_05 : ~halts (TM_from_str "1RB1RG_1LC---_0LE0RD_1LF1LB_1LD0LC_0RA0RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RE0LD_1RF1RB_1RD0RC_0LA0LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20380_06 : ~halts (TM_from_str "1RB1RG_1LC---_0LE0RD_1LF1LB_1LD0LG_0RA0RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RE0LD_1RF1RB_1RD0RG_0LA0LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20380_07 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1LD_1LE0LC_1LB0RA_1RD1LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RF1RD_1RE0RC_1RB0LA_1LD1RF_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20380_08 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1RD_1RA0LE_0LC0RB_1RD0LE_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20380_09 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1RD_1RA0LE_0LC0RB_1RE0LE_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20380_10 : ~halts (TM_from_str "1RB1RG_1LC---_0RA0LD_1LE1LC_1RF0LD_1LC0RF_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20380_11 : ~halts (TM_from_str "1RB1RG_1LC---_0RA0LD_1LE1LC_1RF1RD_1RG0RF_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20380_12 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1LC_0RF0LE_1LF0RG_1RA1LC_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20380_13 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RD_1LF0LE_1LC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20380_14 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RD_1RA0RE_0LE1LF_1LD0LE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
