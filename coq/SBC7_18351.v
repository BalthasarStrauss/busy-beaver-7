(* SBC7_18351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18351_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LE_---0RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LE_0RA0RF_1RE1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LF_0RA0RD_0RF0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LF_0RA0RD_0RG---_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LF_0RA0RD_0RG---_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LF_0RA0RD_0RG0LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_10 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LF_0RA0RD_0RG1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18351_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LG_---0RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LG_0RA0RF_1RE0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LG_0RA0RF_1RE0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18351_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RA_1LB0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
