(* SBC7_16632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC0RF_1LC1RE_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_01 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RA_0LF1RD_0RD0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_02 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RA_0RF1RD_0LD---_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_03 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RF_1LC1RD_1RB---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1LC1RF_1LC1RE_1RB---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1RE1RA_1LC0RF_0LD---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_06 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1RE1RA_1LC1RF_1LC---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_07 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LE_1RE1RA_1LC1RF_1LC---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_08 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_0LF---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_0LF---_1LC1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_1LB---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_1LB---_1LC1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_1LB---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_13 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_1LF---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16632_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_0RE1RA_1LF---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
