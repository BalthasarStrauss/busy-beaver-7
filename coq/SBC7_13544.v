(* SBC7_13544.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13544) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_01 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RE_0RA0RF_0RG0RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RE_0RA0RF_1RG0RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_04 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RE_0RA0RF_1RG0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_1RG0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13544_09 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RF0RD_1RG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13544_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RG_1RB1RF_---0RD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_13544_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LE1LA_0RF1RE_1RA0RG_1RC0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RE1RA_0LF1LE_1LA0LG_1LC0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [1] [1] [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13544_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG0LD_0RE1LE_0LF0RA_1RA1LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13544_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG0LD_0RE1LE_0LF0RA_1RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=1 *)
Lemma sbc7_13544_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LG0LD_1RE0RB_1LF0LG_1RD1LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RG0RD_1LE0LB_1RF0RG_1LD1RA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1] 15000%N. Qed.
