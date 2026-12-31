(* SBC7_13574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13574_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LF0LE_1RA1LD_0RD1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13574_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RF1LE_1RC1LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13574_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0LG0LF_1LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13574_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0LG1RF_0LD---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13574_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF0LC_1RF1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13574_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF0LC_1RF1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13574_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF0LC_1RG---_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13574_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF1RC_0LC---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13574_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0LG---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13574_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1RE1LF_1RF1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13574_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0RE_1LC1LF_1RE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13574_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC1LE_0RA1RF_0LC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13574_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC1RE_0LC1LF_0RE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13574_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RE0LD_1LC0LF_1LB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13574_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RE0LD_1LC1LF_1RC0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
