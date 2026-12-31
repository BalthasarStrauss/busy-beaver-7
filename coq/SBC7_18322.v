(* SBC7_18322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18322_00 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RF_0RE1LD_---1LB_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18322_01 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RF_1LE1LD_1RB---_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18322_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RF_1RE1LD_1RG1RC_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_18322_03 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE1LF_1RE0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18322_04 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE0LB_0RE0RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18322_05 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LE_0RA0RF_1RE1RG_1RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18322_06 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LF_0RE0RF_0RA0RG_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18322_07 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LF_0RE0RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18322_08 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LF_1RE0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E F [1] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18322_09 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC1RB_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18322_10 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC1RB_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18322_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC1RD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18322_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1LC1RD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18322_13 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1RE1LG_1RF0RE_1LC0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18322_14 : ~halts (TM_from_str "1RB0LB_1LC---_1RF1LD_0LE0LB_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
