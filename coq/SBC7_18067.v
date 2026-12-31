(* SBC7_18067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_00 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_---1RF_0RG0RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_01 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_1RB1RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_02 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_1RB1RF_0RD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_1RD0LE_0RG1LF_1RG1RA_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_04 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RF_1RD0LE_0RC1LB_1RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_05 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RF_1RD0LE_0RC1LB_1RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18067_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD0LE_1RF1LE_0RA0LC_0RG---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18067_07 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_0LE1LA_1RD0RB_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18067_08 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LE1LA_1RA0RE_0RF---_1LG0RA_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18067_09 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LE1LA_1RA0RE_1RF---_0RD1LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18067_10 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LG1LA_1RA0RE_0RF0RD_1LG0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_18067_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_0RG0RF_0RA---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18067_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RB_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18067_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD1LA_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18067_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RD1LC_1LA1RE_0RD0RD_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
