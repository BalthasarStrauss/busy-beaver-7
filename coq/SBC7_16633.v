(* SBC7_16633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16633_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LC---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_01 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LC---_1LC1RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16633_02 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LC---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_03 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LF---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_0LF---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1LC---_1LC1RE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_06 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1LC---_1LC1RE_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_07 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1LC---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_08 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1LC---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1LF---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1RF---_1LC1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16633_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RA_1RF---_1LC1RF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111 d1=110 d1a=1 *)
Lemma sbc7_16633_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD1LE_1LC0RA_1RF1LD_1RA0LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [1] [1] [1;1;1] [1;1;0] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16633_13 : ~halts (TM_from_str "1RB1RB_0RC1LB_0RD0RA_1LE1LA_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_0LD0LA_1RE1RA_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16633_14 : ~halts (TM_from_str "1RB1RB_0RC1LB_0RD0RA_1LE1RB_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RB_0LD0LA_1RE1LB_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
