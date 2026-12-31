(* SBC7_13376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13376_00 : ~halts (TM_from_str "1RB0LC_0LA1RC_1RD1RG_0RE0RG_0RF---_1RG0RE_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_0LC0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_02 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_0LC0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_03 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_0LC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_04 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_1RE0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_05 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13376_06 : ~halts (TM_from_str "1RB0LC_0LA1RD_0RD1LC_1RE1LA_1RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13376_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1LB1RE_1RF0RG_0LE1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1RE0RG_0RA0RD_0LG---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_09 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1RE1RF_0RA0RD_0LG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1RE1RF_0RA0RD_1LG0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RF_1RE1RG_0RA0RD_0LG---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RE0RF_0RA0RD_1RG0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RE1RF_0RA0RG_---0RE_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13376_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0LD1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
