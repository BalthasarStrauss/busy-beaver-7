(* SBC7_14366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14366_00 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA---_1LD1RE_0RA0RF_1LE0RB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14366_01 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA---_1LD1RE_0RA0RF_1RG0RB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14366_02 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RA_1LE0LF_0RD1LE_1RC---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LA_1RE0RF_0LD1RE_1LC---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14366_03 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RA_1LE1LF_0RD1LE_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LA_1RE1RF_0LD1RE_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14366_04 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LB0RD_1RC0RE_1RF0LC_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14366_05 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD---_1RE0RA_1LA0RF_1RD0RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14366_06 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_0LE1LF_1RC0RD_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_0RE1RF_1LC0LD_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14366_07 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_0LE1LF_1RC1RC_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_0RE1RF_1LC1LC_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14366_08 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_0LE1LF_1RD1RC_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_0RE1RF_1LD1LC_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14366_09 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC0LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14366_10 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC1LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14366_11 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC1RB_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14366_12 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD1RG_1LE0RB_0LA0RF_---0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14366_13 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RG_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14366_14 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LB0RD_1LE0RE_0LF0LA_1LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1RB0LD_1RE0LE_0RF0RA_1RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
