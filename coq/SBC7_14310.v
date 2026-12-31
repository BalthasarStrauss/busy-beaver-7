(* SBC7_14310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14310_00 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0RB_1LE0LB_1RF1RA_1LD1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_01 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_0LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_0LF1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_03 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_1LC1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_04 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_1RB1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_05 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_1RC1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14310_06 : ~halts (TM_from_str "1RB0LG_0LC---_1RD0LD_1LE0RF_1RE1RF_1RC1LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14310_07 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1RC_0RE0RC_1LF0RA_0LA0RD_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_08 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC0RB_1LC1RF_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_09 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_0LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14310_10 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_0RG1RF_1RG0RA_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14310_11 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LE0RC_1RF1RA_1LA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LE0RD_1RE0LC_1LF1LA_1RA0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14310_12 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14310_13 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14310_14 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1LD_0LC0LG_0RF0RG_1RA1RC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
