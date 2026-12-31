(* SBC7_19956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19956_00 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LD_0LA0LF_1RF1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RD_0RA0RF_1LF1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19956_01 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1LB0LF_1LE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1RB0RF_1RE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19956_02 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1LB0LF_1LE1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1RB0RF_1RE1RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19956_03 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1RA0LF_1LE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1LA0RF_1RE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19956_04 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1RA0LF_1LE1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1LA0RF_1RE1RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19956_05 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0LE_0RC0LF_1LE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_1RE0RE_0LC0RF_1RE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19956_06 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_1LE0LE_0RC0LF_1LE1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_1RE0RE_0LC0RF_1RE1RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19956_07 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RF_0LE---_0LA1LE_1LC0RE_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LF_0RE---_0RA1RE_1RC0LE_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E G [0] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_19956_08 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RF_1LE---_0LA1LE_0RE1RB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LF_1RE---_0RA1RE_0LE1LB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [1;0;1] [1] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19956_09 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RF_1LE0LD_0LF0LA_1RB1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LF_1RE0RD_0RF0RA_1LB1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19956_10 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD---_0RE1RD_1LF1LG_1LA0LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD---_0LE1LD_1RF1RG_1RA0RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19956_11 : ~halts (TM_from_str "1RB1LG_0RC0RD_1RD1RA_0LE0LB_0RA0LF_1LE1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19956_12 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1LA0RF_1LF0LB_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD---_1RA0LF_1RF0RB_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19956_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1LA0RF_1LF0RD_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD---_1RA0LF_1RF0LD_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19956_14 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RA_1LE1LE_0LA0RF_---0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD0LA_1RE1RE_0RA0LF_---0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.
