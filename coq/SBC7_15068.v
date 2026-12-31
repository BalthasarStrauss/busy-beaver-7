(* SBC7_15068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15068_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_1RB1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15068_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_1RB1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15068_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_0LE1LD_1RB1RE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15068_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RA_1RF0LE_0RC1LB_1LG0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15068_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15068_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15068_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15068_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RD_0RA1LE_1LC0RC_1RG1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15068_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0LE1LD_0RC1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15068_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LB_1LF---_1LG1RA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15068_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_0LD0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15068_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_0LD0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15068_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_0LD1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15068_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15068_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
