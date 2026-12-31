(* SBC7_18007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18007_00 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1LB1RE_1RF1RG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1LE0RF_0RF1RF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_02 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_0LG1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_03 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_04 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RB0RF_1RE0RG_0LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_05 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RB0RF_1RE0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_06 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0LG_0RA0RF_0LG0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RA1LB_1RE1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RA1LF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_09 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF0RG_0LA---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18007_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF1LB_0LG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE1RG_0RF0RD_1RA0LC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE1RG_0RF0RD_1RC0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RE_1LC---_1LA1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18007_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RF_1RE---_0RA0RG_1LA1RE_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
