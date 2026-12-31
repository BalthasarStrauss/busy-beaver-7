(* SBC7_20296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20296_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RB_1LC0LD_0LG---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20296_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RB_1LC0LD_1LF0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_20296_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RF_1LC0LD_1RG1RF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE0RG_1RA0LD_1RB0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE1RG_1RA0LD_1RB0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LD_1LE1RG_1RA0LD_1RB0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LC1RA_0RF1RG_0LG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC0RF_1LG0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1RE_---0LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC0LA_1LC1RD_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC0LA_1LC1RE_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC0RF_1LC1RE_0LG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC0RF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC0RF_1LG0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20296_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RD_---0LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
