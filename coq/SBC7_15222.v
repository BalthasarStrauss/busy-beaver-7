(* SBC7_15222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1LC---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1LG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1RA---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1RC---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1RD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_1RG0RE_0LC1LG_1RE---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15222_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1LE_0RC1LD_0LF---_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15222_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1LE_1RG0RE_0LC1LF_1LD---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15222_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1LG_0LE1LD_1RF1RA_0RC---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15222_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_0LE1LD_1RF1RA_1RC---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_15222_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1RE0LE_1LF1LB_0RG1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15222_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1RF0LE_0RC1LB_1LF1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15222_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1RF0LE_0RC1LB_1LF1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15222_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RF_0LE1LD_0RC1RA_---1RA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
