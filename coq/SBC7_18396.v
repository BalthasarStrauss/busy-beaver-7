(* SBC7_18396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18396_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LC1LE_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LD1RE_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1LC_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1RD_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18396_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RB1RE_0RA0RF_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18396_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD0RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18396_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD0RE_1RF1RG_0RA0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18396_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD0RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18396_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RD1LE_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0LF0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RE0LG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RE0RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RE0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18396_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
