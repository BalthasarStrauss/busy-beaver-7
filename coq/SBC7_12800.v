(* SBC7_12800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12800_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE1RF_1LF1RA_0LC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12800_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RC_0RE1LB_1LC0RA_1RD0LG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12800_02 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LB_1LE0RE_0LF1LA_1RC1LD_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RB_1RE0LE_0RF1RA_1LC1RD_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12800_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RG_1LE1RC_0LF1RF_1RG0LD_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12800_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LG_0LA0LE_0RD1LF_0LB1LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1RG_0RA0RE_0LD1RF_0RB1RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12800_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1RE0LC_0RA1RF_1RG1RB_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12800_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RA_1LE1LG_1LA1LF_0LD0LE_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LA_1RE1RG_1RA1RF_0RD0RE_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12800_07 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1RE1LE_1LF0LB_1RD0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1LE1RE_1RF0RB_1LD0LD_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_12800_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RC0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_12800_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1LC0LE_1LF0RB_1RC0LD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12800_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RG0LE_1LC0RA_0LD0LA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LG0RE_1RC0LA_0RD0RA_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12800_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC0RD_1LA0LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC0LD_1RA0RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12800_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC0RD_1LD1LA_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC0LD_1RD1RA_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12800_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_0LB0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12800_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_1RC0RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
