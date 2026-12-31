(* SBC7_14614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14614_00 : ~halts (TM_from_str "1RB0RC_0LC---_1RA1LD_0RD1RE_0RF0LG_1LC0RG_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14614_01 : ~halts (TM_from_str "1RB0RC_0LC---_1RE0LD_0RB1LG_1RF0LA_1LC0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE0RD_0LB1RG_1LF0RA_1RC0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14614_02 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_0LE1RG_0RF0LB_1LB1LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_0RE1LG_0LF0RB_1RB1RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14614_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_0RC0RA_1LF0LF_1RG1LF_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14614_04 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_0RE1LG_1LB1RC_0RE0RB_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14614_05 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_0RE1LG_1LB1RC_0RE0RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14614_06 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_1LE0LG_0LC1RE_0RD0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_1RE0RG_0RC1LE_0LD0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14614_07 : ~halts (TM_from_str "1RB0RC_0LC---_1RF1LD_1LE1RF_0LC0LB_0RD1RG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LF1RD_1RE1LF_0RC0RB_0LD1LG_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14614_08 : ~halts (TM_from_str "1RB0RC_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC1RA_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14614_09 : ~halts (TM_from_str "1RB0RC_0LC---_1RG0LD_0RE1LF_1LF1RC_0LC1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14614_10 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14614_11 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1LC_0RF0LB_1LB---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1RC_0LF0RB_1RB---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14614_12 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1LC_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1RC_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14614_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1LC_1RF0LB_1LF0LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1RC_1LF0RB_1RF0RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14614_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1LE_0RF0LB_1LB1RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1RE_0LF0RB_1RB1LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
