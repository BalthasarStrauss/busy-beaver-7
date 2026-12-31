(* SBC7_19944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19944_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LG_1RE1LF_0RF1RA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RG_1LE1RF_0LF1LA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19944_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RD_0RE0RF_1LE0LF_0LA0LF_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LD_0LE0LF_1RE0RF_0RA0RF_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_02 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE0RF_1LB0LF_0LA1LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE0LF_1RB0RF_0RA1RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_03 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE0RF_1LF0LF_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE0LF_1RF0RF_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19944_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA0LF_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA0RF_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_05 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA1LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA1RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA1LD_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA1RD_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_07 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LF0LF_0LA0LF_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RF0RF_0RA0RF_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19944_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LF0LF_0LA1LD_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RF0RF_0RA1RD_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_19944_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_0RE0RF_1LE0LF_0LA0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_0LE0LF_1RE0RF_0RA0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19944_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RC_0LE1RE_1RF0RB_1LF0LA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19944_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RC_0LE1RE_1RF0RB_1LF0LA_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19944_12 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RC_0LE1RE_1RF0RB_1LF0LA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19944_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LA_0LA0LE_1RD0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19944_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LB0RD_0RE0RF_1LE0LF_0LA0LF_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB0LD_0LE0LF_1RE0RF_0RA0RF_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
