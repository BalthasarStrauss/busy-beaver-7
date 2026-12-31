(* SBC7_17233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17233_00 : ~halts (TM_from_str "1RB1RG_0LC---_0RE0LD_1LE1LB_1RF0LA_0RG0RC_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE0RD_1RE1RB_1LF0RA_0LG0LC_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17233_01 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1RD_0RE0LB_1LF1RC_0LA0RD_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_17233_02 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LE_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17233_03 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1RC_1RE0LC_0LD1RF_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17233_04 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1RC_1RE0LC_0RA1RF_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17233_05 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1RC_1RE0LC_1RA0RF_1LE1RG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17233_06 : ~halts (TM_from_str "1RB1RG_0LC---_1LE0LD_1RC0RC_0LB1LF_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17233_07 : ~halts (TM_from_str "1RB1RG_0LC---_1LE0LD_1RC1LG_0LB1LF_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17233_08 : ~halts (TM_from_str "1RB1RG_0LC---_1LF0LD_1RE1LC_0RC0LF_1RA1RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17233_09 : ~halts (TM_from_str "1RB1RG_0LC---_1LG1LD_0RE1LD_1RA0RF_0RG0LC_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17233_10 : ~halts (TM_from_str "1RB1RG_0LC---_1RA0LD_0RC1RE_1LE1LF_0LG0RF_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_17233_11 : ~halts (TM_from_str "1RB1RG_0LC---_1RC1LD_0LE1RE_0RF0RD_1LB0RA_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17233_12 : ~halts (TM_from_str "1RB1RG_0LC---_1RD0LD_1RA0LE_0RF1RE_1LB0RG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17233_13 : ~halts (TM_from_str "1RB1RG_0LC---_1RD0LD_1RA0LE_0RF1RE_1LB0RG_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17233_14 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC1RD_0LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
