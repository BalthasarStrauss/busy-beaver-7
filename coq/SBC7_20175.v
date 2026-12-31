(* SBC7_20175.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20175) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20175_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0LD0RE_0RB0RG_1RE0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20175_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0RE---_0RB0RD_1RG0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20175_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF1RA_0RE---_0RB0RD_1RG0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20175_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RA0LD_0LE1RC_1RC0LC_0RG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_20175_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RA_0RB0LE_0LB---_0LC0LG_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LA_0LB0RE_0RB---_0RC0RG_0LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_20175_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RA_0RB0LE_0LB---_0LC0LG_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LA_0LB0RE_0RB---_0RC0RG_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20175_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD1RD_0RF0LE_1LA1LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20175_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD1RD_0RF0LE_1LA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20175_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE0LD_1LC0LG_1RB0RG_1RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20175_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE0RG_0RC0RD_1LC---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20175_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RA0RD_1LC---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20175_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20175_12 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE1RG_0RC0RD_1LC---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20175_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE0RG_0RB1RA_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20175_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_0LE0RG_1RC1RA_0RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
