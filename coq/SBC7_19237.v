(* SBC7_19237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0RD_0RB0LE_0LF1LA_0RG---_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19237_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LB0RG_0RA1RF_1RA0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19237_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19237_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_0LB1RG_0RA1RF_1RA0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19237_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC1LD_1RA1RF_1RC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC1LF_1RA1LF_0RC1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19237_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_1RD0LE_0RF1LC_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1LE0LD_1RB0LD_1RA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19237_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LC1RD_1LE0LC_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LC1RD_1LE0LC_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19237_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_0RE1RB_1LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_0RE1RB_1LA0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19237_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_0RA---_1RA0LC_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_0RF0LG_1RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19237_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RB_0RF0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
