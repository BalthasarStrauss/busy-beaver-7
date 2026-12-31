(* SBC7_18078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_00 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_1LG0RG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_01 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_02 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RB0RF_1RE0RG_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_03 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RB0RF_1RE1RG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_04 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RA1LB_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_05 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RF_0RB0RD_0LF0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_06 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF0RD_1RA0LA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_07 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF0RG_1RB---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_0RF1LB_0LA---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_09 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF0RG_0LG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF0RG_1LE---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF1LB_1LD---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18078_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE0RG_1RF1LB_1LE---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE1RG_0RF0RD_1RC0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18078_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RE_1LC---_1LA1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
