(* SBC7_17744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17744_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RE_0LE0LD_0LF0LG_1RA1LB_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LE_0RE0RD_0RF0RG_1LA1RB_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17744_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RB0LD_1LE1LF_0RF0RG_1LB1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LB0RD_1RE1RF_0LF0LG_1RB1LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17744_02 : ~halts (TM_from_str "1RB---_0LC0LC_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D E [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17744_03 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1LG0RE_0RF0RB_1RD0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LE1RA_1RG0LE_0LF0LB_1LD0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17744_04 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LC_1RB0LB_0RF1RE_0RA1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RC_1LB0RB_0LF1LE_0LA1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17744_05 : ~halts (TM_from_str "1RB---_0LC0LE_1LG0RD_1RE1LB_1LF1RC_1LD0LF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RG0LD_1LE1RB_1RF1LC_1RD0RF_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17744_06 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_0RF1LF_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_0LF1RF_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17744_07 : ~halts (TM_from_str "1RB---_0LC0LF_1RA0LD_1LE1LG_0RE1LB_1LC0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LA0RD_1RE1RG_0LE1RB_1RC0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17744_08 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_0RE1LA_1RF1LG_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_0LE1RA_1LF1RG_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17744_09 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE0LF_1RF0RG_1LB1LE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE0RF_1LF0LG_1RB1RE_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17744_10 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE1LB_0RF1RE_1LF1LB_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE1RB_0LF1LE_1RF1RB_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17744_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RB0RD_1RE0LF_1LF0RC_1LB0LE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LB0LD_1LE0RF_1RF0LC_1RB0RE_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17744_12 : ~halts (TM_from_str "1RB---_0LC0RA_0LD0LD_1LE1LG_1LF0LB_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0RD0RD_1RE1RG_1RF0RB_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17744_13 : ~halts (TM_from_str "1RB---_0LC0RB_1LB0RD_1RE0LG_1LF1RB_1LD0LF_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1RB0LD_1LE0RG_1RF1LB_1RD0RF_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17744_14 : ~halts (TM_from_str "1RB---_0LC0RC_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
