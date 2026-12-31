(* SBC7_14534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14534_00 : ~halts (TM_from_str "1RB0RB_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14534_01 : ~halts (TM_from_str "1RB0RB_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RF_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_02 : ~halts (TM_from_str "1RB0RB_0LC---_0RF1RD_1LE1RG_0LG0RA_0RD1LE_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14534_03 : ~halts (TM_from_str "1RB0RB_0LC---_1RD1LD_0RE0LD_1LB1RF_1LC1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_04 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14534_05 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_06 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_07 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_08 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RF_0RF0LB_1LB1RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LF_0LF0RB_1RB1LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_09 : ~halts (TM_from_str "1RB0RB_0LC---_1RE1LD_0LE0RF_0RF0LB_1LB1RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LE1RD_0RE0LF_0LF0RB_1RB1LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14534_10 : ~halts (TM_from_str "1RB0RB_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_11 : ~halts (TM_from_str "1RB0RB_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14534_12 : ~halts (TM_from_str "1RB0RB_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14534_13 : ~halts (TM_from_str "1RB0RB_0LC0LC_1RD1LD_0RE0LF_0RG1RA_0LB---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14534_14 : ~halts (TM_from_str "1RB0RB_0LC0LC_1RD1LD_0RE0LF_0RG1RA_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
