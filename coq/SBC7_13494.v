(* SBC7_13494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE0RF_0RF1RF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE0RF_1LB1RF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1LC_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1LC_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1RD_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1RD_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1RD_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_13494_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RC1RE_0RA0RF_1RD0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [0] [1] [1;1;1;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13494_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD0RE_1RF0RG_0RA1LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13494_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD0RE_1RF1RG_0RA1LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0LC0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0LF_0RG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_0LG0RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_0LG0RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13494_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_0LG1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
