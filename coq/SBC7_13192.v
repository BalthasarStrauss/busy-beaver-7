(* SBC7_13192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13192_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13192_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LB1LE_0LF0LA_1RB1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RB1RE_0RF0RA_1LB1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13192_02 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1LB_0LB1RD_0LG0LA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LC_1RE1RB_0RB1LD_0RG0RA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13192_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE1RB_0RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE1LB_0LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13192_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE1RC_1LF1LC_1LA0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE1LC_1RF1RC_1RA0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13192_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE1RD_1LF1LC_1LA0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE1LD_1RF1RC_1RA0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13192_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE0LG_1LB1LC_0LA0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE0RG_1RB1RC_0RA0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13192_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE0RF_1RG1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE0LF_1LG1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13192_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RD_0LF0RD_1RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13192_09 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA1RB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA1LB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13192_10 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE1RE_0LF0RD_1RA1LD_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13192_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RA_1LG0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LA_1RG0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13192_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LG0LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RG0RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13192_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RA_1LD1LE_1RB0LF_1LG0LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LA_1RD1RE_1LB0RF_1RG0RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13192_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE0RG_1LA1LF_0LG0RC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RG0LC_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
