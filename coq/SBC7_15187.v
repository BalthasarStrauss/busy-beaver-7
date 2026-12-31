(* SBC7_15187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RD0RE_1RB0LA_1RE1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG0LB_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LC_---0RA_1RG0LC_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LC_1RF0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15187_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC---_1LA0LA_1RE0RD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC---_1RA0RA_1LE0LD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15187_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0RB0LG_1RF0RC_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15187_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE0LB_1RE1LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15187_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE0LB_1RE1LF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15187_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE0LB_1RF0LB_1RA1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15187_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE1LD_1RD0LB_1RA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15187_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_1LE0LB_0RB0LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15187_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_1LE0LB_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
