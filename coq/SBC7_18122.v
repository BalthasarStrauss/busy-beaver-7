(* SBC7_18122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_00 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_01 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_02 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_03 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RF_1RF0RF_0LF1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_04 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RG_1RF0RD_0RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18122_05 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RG_1RF0RD_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18122_06 : ~halts (TM_from_str "1RB0LA_0LC0LF_1LA0RD_1RE---_1LB0RF_0RC1LG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18122_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LA_1RE1RF_1LA0RB_0RG---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18122_08 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA0RD_1RE0RF_0LD1RG_1LB---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18122_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RA1LD_0LE0RB_1LA1RG_1RD1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18122_10 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1RD_0RB1LA_0LD1LC_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18122_11 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1RD_0RB1LA_0LE1LA_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18122_12 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1RD_0RB1RE_0LE1LA_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18122_13 : ~halts (TM_from_str "1RB0LA_0LC1RG_0RE1RD_0RB0RE_0LF0RD_1LA1LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18122_14 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RG_1LE0RB_1RC0RF_1LA0LG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
