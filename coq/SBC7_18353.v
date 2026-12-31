(* SBC7_18353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18353_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RA1RF_0RA0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RF0RD_1RB0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RF0RD_1RC0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RF0RD_1RC0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1LF_0RA0RD_0RF0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1LF_0RA0RD_0RF1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1LF_0RA0RD_0RG0LE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1LF_0RA0RD_0RG1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18353_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_---1LD_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RA0RD_---0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_10 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RA0RD_---0LG_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RA0RD_---0LG_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18353_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RA0RD_---0LG_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18353_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18353_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RG_0LE1RF_0RA0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
