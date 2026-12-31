(* SBC7_20408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20408_00 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RC_1RF1RE_1LF0LF_1LG1LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0RD1LC_1LF1LE_1RF0RF_1RG1RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20408_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LC_0LF1RE_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20408_02 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LD_0LF1RE_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20408_03 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LE_0LF1RE_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20408_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RA_1RC0LE_1RF1LE_1RA1LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20408_05 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RA_1RG1LE_0LD1LF_0LA1LD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LA_1LG1RE_0RD1RF_0RA1RD_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20408_06 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RA_1RG1LE_0LD1LF_0LA1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LA_1LG1RE_0RD1RF_0RA1RD_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20408_07 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RA1LE_1LF0LF_1LG1LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LA1RE_1RF0RF_1RG1RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20408_08 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LD_0LE0RG_1LF1RE_1RA0LC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20408_09 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LD_0LE0RG_1LF1RE_1RA0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20408_10 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LD_0LE0RG_1LF1RE_1RA0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20408_11 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LE_0LE1RF_1LC1RE_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20408_12 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1RF_0LE0RB_0LA1LE_1LA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20408_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0LG_0LF1LE_0LC0LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0RG_0RF1RE_0RC0RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20408_14 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0LG_1LF1LE_0LC0LD_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0RG_1RF1RE_0RC0RD_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
