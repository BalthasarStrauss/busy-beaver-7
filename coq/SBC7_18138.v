(* SBC7_18138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18138_00 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE1RG_0RF0RD_1RA0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18138_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RF_1RE0RG_0RA1LC_1LA0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18138_02 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1RD_1LA0RG_---1RF_1RD0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18138_03 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LC_0RE1RF_0LF---_1RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18138_04 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LC_1RE1RF_1RB---_1RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18138_05 : ~halts (TM_from_str "1RB0LC_0LA1RF_0RD1RE_0LE0LG_1LA---_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18138_06 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LC_1RD1RE_1RA0RF_1RE0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18138_07 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LC_1RD1RE_1RA0RF_1RE1RG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18138_08 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_18138_09 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD1LC_0RE1RB_1LG0RF_0RG1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A E [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_18138_10 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD1LC_0RE1RB_1LG1RF_0RG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A E [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18138_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_0LF1LD_1RE1LG_1RG0RC_0RE---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18138_12 : ~halts (TM_from_str "1RB0LC_0LC1LE_0LG1LD_1RE1LF_1RF0RE_1RA0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18138_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RB0RE_1RG0RF_1LE1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18138_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RB0RE_1RG1RF_0RA0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
