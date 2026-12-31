(* SBC7_18074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18074_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RF_0RE0LD_1LF0LG_1LA1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18074_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1LE_1LE0RG_0LF0RC_0LA---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18074_02 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1RE_0LA0RB_0LE1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18074_03 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RG_0LG0LF_0LA0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18074_04 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RG_0LG0LF_0RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18074_05 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD---_1LE0RG_0LG0LF_1RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18074_06 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD1RF_---1LE_1LA1RA_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18074_07 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RE1RG_1RF0RD_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18074_08 : ~halts (TM_from_str "1RB0LB_1LC---_0RG1RD_1RF0LE_1LD1RE_1RG0LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18074_09 : ~halts (TM_from_str "1RB0LB_1LC---_1LE0LD_1LC1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18074_10 : ~halts (TM_from_str "1RB0LB_1LC---_1LE0LD_1RD1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18074_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RC1RD_1RG1RE_0LF0LG_0RA1LF_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18074_12 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LD0LB_1RE1RF_0RD---_1RG0RA_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18074_13 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD0LB_1RE1RF_---0RD_1RG0RA_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18074_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_0RE0LF_1RA1RD_0LG---_1LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
