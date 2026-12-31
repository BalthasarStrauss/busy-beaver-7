(* SBC7_15167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0LB_0LA0RE_1RF0LC_0RD0RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15167_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_0LE1LB_1RF1RE_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15167_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_0LE1LB_1RF1RE_1RA1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15167_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_1LC0LF_0RB0RA_0RC1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15167_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_1LC0LF_0RB0RA_0RC1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15167_07 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0LD_1LC0LF_0RB0RA_0RC1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15167_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE1RB_1LA0RC_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE1LB_1RA0LC_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15167_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_1LA1LE_1RF0LB_1RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15167_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB---_0RA0RC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15167_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE0LD_1RA1LF_0RD1RE_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_12 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE0LD_1RA1LF_1RG0RD_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0RE0RD_1LA1RF_1LG0LD_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_13 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LE0RD_0LA1LE_0LF0RF_1RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0RE0LD_0RA1RE_0RF0LF_1LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15167_14 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LE0LD_1RA0LA_0RD0RF_1RD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
