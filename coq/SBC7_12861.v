(* SBC7_12861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12861_00 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12861_01 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LG_0LB1LA_0LC0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RG_0RB1RA_0RC0LG_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12861_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RG_0LB0RG_0LC0RE_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LG_0RB0LG_0RC0LE_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12861_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LG_1LE0RE_0LB1LA_0LC0RD_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RG_1RE0LE_0RB1RA_0RC0LD_0LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12861_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0RE0RC_1LF1RB_0LG1RG_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12861_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_0RE0RC_1LF1RB_0LG1RG_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12861_06 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LA_0LB1RE_1LC0RF_0LG0RD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RA_0RB1LE_1RC0LF_0RG0LD_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12861_07 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RG_0LF0RE_1LC0RF_1LA1RC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12861_08 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RG_1LC0LE_1LF0RF_0LG0LD_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12861_09 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0LB_1LD1LE_0LG0LF_1LE0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_0LD0RB_1RD1RE_0RG0RF_1RE0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12861_10 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0LF0LE_1LD0LD_1RF0RC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12861_11 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RF_1LE0RC_1LG0LF_1LE0RD_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12861_12 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RB_0LE1RG_0RF1LE_0LA0LD_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12861_13 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_1LA0RA_1LF1RE_1RD0LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12861_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LE_1RF1LE_0LC0RD_0RE0RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
