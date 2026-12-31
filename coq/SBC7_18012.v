(* SBC7_18012.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18012) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18012_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RB0RE_1RG0RF_1LE1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18012_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RB1LA_1RF0RD_1RA0LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18012_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_0LE0LC_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18012_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RD_1LA0RG_---1RF_1RD0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18012_04 : ~halts (TM_from_str "1RB0LC_1LC---_0LF1RD_1LA0RE_1RC1RG_1RF1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18012_05 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RE1RB_0RA1LB_1RF1RE_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18012_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RE1RA_1RG0RF_0RB1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_18012_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RD0LC_1LE1RF_1LB0RD_1RA1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18012_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_1RE0RA_---0LF_0RG1LC_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18012_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD0LB_0LC1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18012_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0LC0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18012_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18012_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_1LA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18012_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LA1RD_0LF0RE_1RC1RG_---1RC_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18012_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RF0LD_0LE1RC_1RF1LC_0RA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
