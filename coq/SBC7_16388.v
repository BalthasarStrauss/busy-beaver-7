(* SBC7_16388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RG_0LE0RG_1LD1RF_0LA---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RG_0LE1LB_1LD1RF_0LA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16388_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RG_0LE1LB_1LD1RF_0LA---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16388_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LB1LF_0LG0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RB1RF_0RG0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1LF0RD_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1RF0LD_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16388_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_1RA0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_1LA0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_1RE0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_1LE0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RD1LE_0LA---_0LG0RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0LD1RE_0RA---_0RG0LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16388_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE0RG_1LD1RF_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16388_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE0RG_1RC1RF_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16388_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_1LE0RG_0RG1LF_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16388_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RA_1RE0LG_0LA---_0RC0LG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16388_13 : ~halts (TM_from_str "1RB1LF_0RC0RC_0LC1RD_0RE---_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16388_14 : ~halts (TM_from_str "1RB1LF_0RC0RC_0RD0LE_1RE0RC_1LA1RB_0RF0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
