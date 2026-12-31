(* SBC7_18098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_0RG0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_1RG0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_1RG0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_1RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RG_0LG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18098_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RG_0RD0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18098_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RF_1LB1RE_0RA0RG_0RD---_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA1RE_0RG1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0RG_1RE1LA_1RF0RF_1RA1RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_0LB1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_0RA1LA_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1LA1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RA1LA_---0RF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1RA1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18098_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RF_1LE1LA_1RA1RG_---1LE_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
