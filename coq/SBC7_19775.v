(* SBC7_19775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19775_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LC_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RC_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19775_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RF_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19775_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_0LA---_0LF0LG_1RA0RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_0RA---_0RF0RG_1LA0LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19775_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_0LA---_0LF0LG_1RA1RA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_0RA---_0RF0RG_1LA1LA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19775_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_0LA---_0LF0LG_1RA1RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_0RA---_0RF0RG_1LA1LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19775_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_1LA---_0LF0LG_1RA0RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_1RA---_0RF0RG_1LA0LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19775_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_1LA---_0LF0LG_1RA0RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_1RA---_0RF0RG_1LA0LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19775_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_1LA---_0LF0LG_1RA1RA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_1RA---_0RF0RG_1LA1LA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19775_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD0LC_1LA---_0LF0LG_1RA1RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD0RC_1RA---_0RF0RG_1LA1LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19775_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_0RG0RA_0LC---_0RD0LC_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19775_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_0RG0RA_0LC---_0RD1RB_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19775_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_0LB0LD_0RA0RE_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19775_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_0LC---_0LF0LB_0RA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE0RD_0RC---_0RF0RB_0LA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19775_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LC0LD_1RB0RE_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19775_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LC1LG_0RE0RA_1RA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
