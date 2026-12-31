(* SBC7_19153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19153_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG0RE_1LB1RA_0RC1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG0LE_1RB1LA_0LC1RB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19153_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RA0LE_1LG1LC_1RA0RD_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LA0RE_1RG1RC_1LA0LD_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19153_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RA0LE_1LG1LC_1RA0RF_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LA0RE_1RG1RC_1LA0LF_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19153_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LC_1RF0LE_1LG1LC_1RA0RF_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RC_1LF0RE_1RG1RC_1LA0LF_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19153_04 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LE_1RA0LC_0LB0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC0RF_0LE0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC0LF_0RE0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0LA0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0RA0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0LE0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0RE0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0LF0RD_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0RF0LD_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0LG0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0RG0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_10 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0RG0RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0LG0LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_11 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_0RG0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_0LG0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_1LB0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_1RB0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_13 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_1RA0RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_1LA0LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19153_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LG_1RA0LE_1LC1LC_1RA0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RG_1LA0RE_1RC1RC_1LA0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
