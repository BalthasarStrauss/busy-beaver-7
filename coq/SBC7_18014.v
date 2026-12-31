(* SBC7_18014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18014_00 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RG_0RB1LE_0RA0RA_0LA0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_01 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_0RF0LB_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_1RF0LB_0LD---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18014_03 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA1RD_0LE0RF_---1RC_1RC1RG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_1LA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18014_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0RE_1LA0LE_0LG0RF_0RB1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0LC0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0LF_1RF---_0RB0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RF_1RD---_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_18014_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RB_1LE1RE_1LA0RA_0LE1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18014_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_1RD1RE_1LA0RB_1RG0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18014_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA0RD_1LE---_0LC0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18014_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_0RD1LD_1RG---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
