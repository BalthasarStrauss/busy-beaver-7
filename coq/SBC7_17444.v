(* SBC7_17444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17444_00 : ~halts (TM_from_str "1RB---_0LC---_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17444_01 : ~halts (TM_from_str "1RB---_0LC0LA_0LD0LD_1LE1LG_1RF0LB_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RD0RD_1RE1RG_1LF0RB_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17444_02 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RD_1RE1LB_1LF1RC_0LA0LG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LD_1LE1RB_1RF1LC_0RA0RG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17444_03 : ~halts (TM_from_str "1RB---_0LC0LE_0RG0RD_1RE0LF_1LD1RC_1LG0LF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LG0LD_1LE0RF_1RD1LC_1RG0RF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17444_04 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE1RB_0LF0RG_1LB1LF_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE1LB_0RF0LG_1RB1RF_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17444_05 : ~halts (TM_from_str "1RB---_0LC0LE_1LE0RD_1RE1LB_1LF1RC_1LG0LF_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RE0LD_1LE1RB_1RF1LC_1RG0RF_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17444_06 : ~halts (TM_from_str "1RB---_0LC0LF_0RD0RB_1LC0RE_1LF0RF_1LA1LG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0LD0LB_1RC0LE_1RF0LF_1RA1RG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17444_07 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LG_0LA1LF_1LB1LG_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RG_0RA1RF_1RB1RG_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17444_08 : ~halts (TM_from_str "1RB---_0LC0LF_1RA0LD_1LE0RD_0RE1LB_1LC0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LA0RD_1RE0LD_0LE1RB_1RC0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17444_09 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_0RE1LA_1RF1LB_1LD0RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_0LE1RA_1LF1RB_1RD0LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17444_10 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE1LA_1RF0RG_1LB1LE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE1RA_1LF0LG_1RB1RE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17444_11 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1LD_1LB1RE_0RD1LF_0LA0RD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE1RD_1RB1LE_0LD1RF_0RA0LD_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17444_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RB0RD_1RE0LF_1LF0RC_1LB0LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LB0LD_1LE0RF_1RF0LC_1RB0RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17444_13 : ~halts (TM_from_str "1RB---_0LC0LG_1RB0RD_1RE1LF_1LF0RC_1LB0LE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LB0LD_1LE1RF_1RF0LC_1RB0RE_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17444_14 : ~halts (TM_from_str "1RB---_0LC0RA_0LD0LD_1LE1LG_0RF0LB_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0RD0RD_1RE1RG_0LF0RB_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
