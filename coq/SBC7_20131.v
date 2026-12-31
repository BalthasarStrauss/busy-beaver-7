(* SBC7_20131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20131_00 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD---_1RF0LE_1LD1LF_0LB0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20131_01 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD1RF_0RA0LE_1LA1LE_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_20131_02 : ~halts (TM_from_str "1RB1RD_0LC---_---1LD_1LE1RF_1RA0RG_0RE1LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_20131_03 : ~halts (TM_from_str "1RB1RD_0LC---_0LD1LC_1RE0LF_0RF1LG_1RA0LE_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20131_04 : ~halts (TM_from_str "1RB1RD_0LC---_0LE0RD_0RE0RC_1LF1RG_0LG1LA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20131_05 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0RD_0RE1RB_1LC1RF_1RG0LG_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20131_06 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0RD_1RE0RB_1RC0LC_1LG1RF_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20131_07 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_1RF0LE_0RB1LF_0LC0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20131_08 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_1RF0LE_0RE1LF_0LC0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20131_09 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_1RF0LE_0RF1LF_0LC0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20131_10 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_1RF0LE_1LD1LF_0LC0RG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20131_11 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA0LF_0RB1RC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20131_12 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA1LF_0RG1LF_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20131_13 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_0RE0RA_1RF0RE_1LG0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_20131_14 : ~halts (TM_from_str "1RB1RD_0LC---_1RB1LD_1LE1RF_1RA0RG_0RE1LF_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E D [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.
