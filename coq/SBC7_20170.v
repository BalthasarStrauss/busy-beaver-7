(* SBC7_20170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20170_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_1LG0RA_0RE0RC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_20170_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0RA_0RC---_1LF1LA_0LG0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0LA_0LC---_1RF1RA_0RG0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20170_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF0RD_0RB0LE_0RF1LG_1RC1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20170_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE0RG_0RC0RD_0LA---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20170_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RA0RD_0LA---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20170_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE1RG_0RC0RD_0LA---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20170_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA1LD_0LE0LF_1RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20170_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA1LD_0RE0LF_---0LF_1LB0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20170_08 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RC---_0LF0RB_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LC---_0RF0LB_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20170_09 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0LE---_1LC1RB_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20170_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0LE---_1LC1RE_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20170_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0RE0LB_0LB---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20170_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF1RD_0LB0RE_1RC0RB_0LA0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20170_13 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA0LD_1LE0RB_0LF0LG_0RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LA0RD_1RE0LB_0RF0RG_0LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20170_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1LA1RE_0RC0RF_0LE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
