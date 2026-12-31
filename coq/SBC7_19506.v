(* SBC7_19506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19506_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0RA_1RE0LE_1RB0RC_1RG1RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19506_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1LG_1RE0LB_0RB---_1LB0LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD1RG_1LE0RB_0LB---_1RB0RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19506_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RC0LD_1LE1RA_1RD0LG_0RD1RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RC1LD_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0LC1RD_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RC1LD_1LE0LG_0LB0LD_1RB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0LC1RD_1RE0RG_0RB0RD_1LB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RC1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0LC1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RC1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0LC1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19506_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD0LD_1LE1RA_1RD0LG_0RD1RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19506_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1LG_1LB0RE_0RF0LD_0LA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RA_1RB1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LA_1LB1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RA_1RB1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LA_1LB1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RF_1RB1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LF_1LB1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RF_1RB1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LF_1LB1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RF_1RE1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LF_1LE1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19506_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LA0RF_1RE1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RA0LF_1LE1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
