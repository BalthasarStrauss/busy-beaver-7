(* SBC7_16579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16579_00 : ~halts (TM_from_str "1RB1LG_1RC1RE_1RD---_1RE1RC_1RF0RB_0LA0LA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16579_01 : ~halts (TM_from_str "1RB1LG_1RC1RE_1RD1RA_0LE0RB_1RD1RF_1LC---_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0LC_1LE1RG_0LB0RC_0LC---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_03 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0LD_1LE1RG_0LB0RC_1LE---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD0LF_1LE1RG_0LB0RC_1LE---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16579_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RA_0LG0LE_0LC0LF_0RE---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16579_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RD_0RF0LE_1LA1LD_1RC0RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_16579_07 : ~halts (TM_from_str "1RB1RA_0LB1RC_0RD0LE_1RE1RF_1LC0LG_0RA---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_08 : ~halts (TM_from_str "1RB1RA_0LC---_0LE0RD_1LC0RF_1RF0LA_0RG0RG_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_09 : ~halts (TM_from_str "1RB1RA_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_10 : ~halts (TM_from_str "1RB1RA_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC1RB_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_11 : ~halts (TM_from_str "1RB1RA_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_12 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LC_1RE1RF_0LF1LG_0RG1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16579_13 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE0LD_1LB1RF_0RG1LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16579_14 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
