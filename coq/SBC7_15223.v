(* SBC7_15223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LF_1LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0LA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0LE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0RB---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0RE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1LA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1LE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1LG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1RA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1RC---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1RD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15223_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_1RG0RE_0LC1LG_1RE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
