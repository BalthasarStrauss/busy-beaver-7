(* SBC7_13543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13543_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG0LD_0RE1LE_0LF0RA_1RA1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13543_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG0LD_0RE1LE_1LF0RA_1RG0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13543_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG0LD_0RE1LE_1LF0RA_1RG1RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13543_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RD0LD_1LE0RA_1LF1LG_1LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0LD0RD_1RE0LA_1RF1RG_1RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13543_04 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RG0LD_0RE1LE_0LF0RA_1RA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1LB1RE_0RA0RF_0RG0RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1LB1RE_0RA0RF_1RG0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_09 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13543_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
