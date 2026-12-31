(* SBC7_18333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18333_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB0LD_1LC1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18333_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LB_1LA1LD_1RG1RF_---0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18333_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LD_1LE1RG_0RF0RA_0RD0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18333_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RG0RD_1RE0LE_1LA1RC_1LE---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18333_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD0LD_1LE1RE_0RA0RG_1LD---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_18333_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18333_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RE0RD_1RF1LC_0RB0LF_1LA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18333_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18333_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18333_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LB_1RF1RE_1RF0LF_0RA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18333_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LB_1RF1RE_1RF0LF_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18333_11 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RD_0RF0LE_1LG0LC_0LA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=11 *)
Lemma sbc7_18333_12 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RE_0LE0LA_1RF1LG_0RC0RF_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18333_13 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD1LE_1LB1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18333_14 : ~halts (TM_from_str "1RB0LB_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
