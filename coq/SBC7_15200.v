(* SBC7_15200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LB_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LC_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LC_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15200_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1RB_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_04 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1RC_1RE0LE_0RB1LF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15200_05 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1RD_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15200_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LC_0LE1RA_1LA0RF_1LC---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15200_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LC_0LE1RA_1LA0RF_1RA---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15200_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LC_0LE1RA_1LF0RB_1RB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RE0RB_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RE0RD_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15200_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RE1RD_1RE0LE_0RB1LF_0LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15200_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0LE1RA_1LA0RF_1RA---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15200_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD0LB_1LC1RE_1RF0LD_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15200_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RF1RD_1RF1LE_1RA0LB_0LA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.
