(* SBC7_17293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_17293_00 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0LD_0LC0LE_0RF1RA_1LD1RC_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17293_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1LE0LC_1LF0LB_1RA1RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17293_02 : ~halts (TM_from_str "1RB1RG_1LC---_1LF1LD_0LE0RC_1RD1LE_1RA0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17293_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LF1LD_0LE0RC_1RD1LE_1RA0RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17293_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LF1RD_1RE0LE_0RA1LF_0LD0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17293_05 : ~halts (TM_from_str "1RB1RG_1LC---_1LG1RD_1RE0LE_0RA1LF_0LD0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17293_06 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1LC_0LC0RE_1LF1LD_1RA0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17293_07 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1LC_0LC0RE_1LF1LD_1RA0RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17293_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RD_0RF0LE_1LF1LD_1RA0RG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17293_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RB_0LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17293_10 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RB_1LE1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17293_11 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RB_1RA0RF_1LE1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17293_12 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RD_0LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17293_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RD_1RA0RF_1LE1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17293_14 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1RD_1LF0LE_1LC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
