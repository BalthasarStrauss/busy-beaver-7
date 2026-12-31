(* SBC7_17124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LC_1RA0RC_0RE0RA_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LG_1RA0RC_1RE0RA_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0RG_1RA0RC_0RE0RA_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_04 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE1LC_1RA0RC_0RE0RA_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_05 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA0RG_0RE0RA_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_06 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LG_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17124_07 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE1LF_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17124_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE1LF_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17124_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0RE0LC_1RA0RF_1RG0LA_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17124_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1RD_1LE0RF_1RA0LC_1RD1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LB_1RA0RC_0RE0RA_1RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_12 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LC_1RA0RC_0RE0RA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_13 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LC_1RA0RC_0RE0RA_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17124_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LC_1RA0RC_0RE0RA_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
