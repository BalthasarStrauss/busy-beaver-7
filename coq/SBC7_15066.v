(* SBC7_15066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LC0LD_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA0RG_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA0RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA1RG_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA1RG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA1RG_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RE1RA_1RA1RG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15066_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_0LE1LD_1RF1RA_1RG0RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15066_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0RA_0LE1LE_1LB0RF_1LG0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RG_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG0RG_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1LG1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15066_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB---_0LE1LD_1RE1RA_1RA0RG_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
