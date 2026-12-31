(* SBC7_13412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LB_0RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LG_0RA0RF_0LG0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0LG_0RA0RF_1LG0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13412_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_0LF1LF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_0RA1LB_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_0RA1LB_1RE1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13412_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_0RA1LF_---1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RA0LF_0RD1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RG_0RA0LF_0RD1RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RE_0RA0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_10 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RE_0RA0RF_1RB0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RE_0RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13412_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE1RF_0RF0RD_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13412_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_1RE1RF_0RB1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13412_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_1RE1RF_0RB1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
