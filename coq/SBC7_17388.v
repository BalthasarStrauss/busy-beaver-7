(* SBC7_17388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17388_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1LF_1LD0RG_0LG0LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RB1RF_1RD0LG_0RG0RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17388_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1RB_0LB1LG_0LE1LC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RB1LB_0RB1RG_0RE1RC_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_02 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE0LG_0RA1LF_0LD0LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE0RG_0LA1RF_0RD0RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE1RB_0RA1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE1LB_0LA1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17388_04 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0RE_1LB1LC_0LA1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0LE_1RB1RC_0RA1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17388_05 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LA_0RE0RE_1LF0LA_0LG0LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RA_0LE0LE_1RF0RA_0RG0RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17388_06 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE0LG_0RB1LF_1LD0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_1RE0RG_0LB1RF_1RD0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LG_0LE1RB_1RA1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RG_0RE1LB_1LA1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_1RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_1LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_1RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_1LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17388_10 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RG_1LB1LF_0LD1LD_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_0RD1LG_1RB1RF_0RD1RD_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17388_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_0RA1LG_0RF1LF_1RC0LF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RC0RD_0LA1RG_0LF1RF_1LC0RF_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17388_12 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LF_1LE1RB_1LC0LE_0LG0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RF_1RE1LB_1RC0RE_0RG0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17388_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LC0RD_1RB0LE_1LF1LD_0LD0LA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RC0LD_1LB0RE_1RF1RD_0RD0RA_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17388_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LE_0LE0LG_0RA1LF_0LD0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RE_0RE0RG_0LA1RF_0RD0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
