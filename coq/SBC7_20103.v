(* SBC7_20103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20103_00 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LD1LC_0LB0LF_1RB1LE_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1RD1RC_0RB0RF_1LB1RE_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20103_01 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LD1LC_0LB0LF_1RB1LE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1RD1RC_0RB0RF_1LB1RE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LD1LD_1LA0LD_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_20103_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1RD_1LE0RA_1LG0LF_---1LE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20103_04 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_1LA0LD_1RF0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_05 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LB1LD_0RA0LE_1RA1LE_1RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LB1LD_0RA0LE_1RA1LE_1RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_20103_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LD1LD_1RD0LE_1LC0RF_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20103_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RB1LD_---0LE_1LA0LE_1RG0LE_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC0RF_0RG0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC0RF_1RG0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC0RF_1RG0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC1LC_0RG0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC1LC_1RG0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20103_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RD0LD_0RA1LE_0LC1LC_1RG0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
