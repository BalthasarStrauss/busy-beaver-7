(* SBC7_16631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16631_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_01 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LC_0LE---_0LF1LE_1RF1RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_02 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LC_0LE---_0LF1LE_1RG1RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_03 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LD_0LE1RF_1RG1RF_1LC---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LC0RF_1LC1RE_0LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LC0RF_1LC1RE_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_06 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LC1RF_1LC1RE_1RB---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_07 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LE0RF_1LC1RE_0LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_08 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LE0RF_1LC1RE_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_0LE1RF_1LC1RE_1RB---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC---_0LF1RD_1RG1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC---_0LF1RE_1RG1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC0RF_1LC1RD_0LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_13 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC0RF_1LC1RD_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16631_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC0RF_1LC1RE_0LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
