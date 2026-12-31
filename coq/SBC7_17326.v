(* SBC7_17326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_00 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_02 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_03 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_04 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LC_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_05 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LD_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_06 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LE_0LF0RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_07 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0RF_0LE0LE_0LF1RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_17326_08 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0LE_1RC1LE_0LG0RF_1RA0LD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0RE_1LC1RE_0RG0LF_1LA0RD_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17326_09 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_0RF0LE_0RA1LF_0LA0LG_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_17326_10 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0LA1LE_0RA1RF_1LD0LF_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17326_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_1LE0RE_1RA1RF_0RC0LF_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17326_12 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17326_13 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LD_1LE1RF_0LA1LE_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_17326_14 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LE_1LC0RF_1LD0LC_1LG0RC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RE_1RC0LF_1RD0RC_1RG0LC_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.
