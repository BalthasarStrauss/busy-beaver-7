(* SBC7_18406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE0RG_0RA0RD_1LF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE0RG_1LC0RD_1LA0RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1LG_0RA0RD_1LA0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_1LA---_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_1LA0LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_1LA0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18406_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_1LF0LC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_1LC0RD_1LA0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RG_1RE---_0RA0RF_1RE0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RG_1RE---_0RA0RF_1RE1RG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00101 d1a=- *)
Lemma sbc7_18406_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RG_---1RE_1RF0RC_0LE1LF_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;1] [1] [0;0;1;1;1] [0;0;1;0;1] [1;1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18406_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RE_---1LC_0LG0RF_0RA1RC_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_18406_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1LB_1RE0LG_1RB0RF_0RB---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18406_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LF_0RE0RG_1RA1RD_0LC1LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18406_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD---_1LA0LE_0RF0RA_1RG0RF_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
