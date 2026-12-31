(* SBC7_15004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15004_00 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD---_1LE0RF_1LG1LF_1RA0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RD_1RD---_1RE0LF_1RG1RF_1LA0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_01 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0LF_0LE0RA_1RB0LB_0RG---_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_02 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1LF_0LE0RA_1RB0LB_0RG---_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15004_03 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RA_0RE0RG_0LA1LE_0LG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_04 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0LF_1RB0LB_0RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_05 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15004_06 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15004_07 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15004_08 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_10 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15004_11 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_12 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_13 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15004_14 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
