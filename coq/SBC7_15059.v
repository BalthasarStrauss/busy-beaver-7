(* SBC7_15059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15059_00 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RF_1LE1LG_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LF_1RE1RG_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15059_01 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15059_02 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_1LE0RG_1RA1RG_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15059_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RA0LE_1LG1LC_1RA0RD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LA0RE_1RG1RC_1LA0LD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15059_04 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RA0LE_1LG1LC_1RA0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LA0RE_1RG1RC_1LA0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15059_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RF0LE_1LG1LC_1RA0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LF0RE_1RG1RC_1LA0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1RF1LC_0LE0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1LF1RC_0RE0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1RA0RE_0RF0LF_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15059_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_10 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_11 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1RG1LE_0RF1RA_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1RG1LE_0RF1RA_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15059_13 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1RG1LE_0RF1RA_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15059_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LG_0LE1LD_1LF0LC_0LA1RA_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RG_0RE1RD_1RF0RC_0RA1LA_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
