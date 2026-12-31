(* SBC7_17636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17636_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RB1LD_0LE1LA_1LF1LB_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LB1RD_0RE1RA_1RF1RB_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17636_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1LD_0LE1LA_0RF0LG_1LG0RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LE1RD_0RE1RA_0LF0RG_1RG0LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17636_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_0LF0LF_1RA1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_0RF0RF_1LA1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17636_03 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0LD_1LE1LG_1RF0LC_0LB0RC_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0RD_1RE1RG_1LF0RC_0RB0LC_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17636_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LC1LD_1LE0LC_1LF0LA_1RG1LB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RC1RD_1RE0RC_1RF0RA_1LG1RB_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17636_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LG0RB_1LD1LF_0LE0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RG0LB_1RD1RF_0RE0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17636_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA1LG_0RF0RA_1RB1RC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA1RG_0LF0LA_1LB1LC_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17636_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LE1LG_0RF0RA_1RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RE1RG_0LF0LA_1LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17636_08 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE0LC_1LF1LG_1LA0RD_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE0RC_1RF1RG_1RA0LD_1LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17636_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RA1LF_0LD0RE_0LG0RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LA1RF_0RD0LE_0RG0LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17636_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_0LB0LG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_0RB0RG_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17636_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_1RD0LG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_1LD0RG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17636_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD1RF_0LG0LB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD1LF_0RG0RB_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17636_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_1LB0RD_0LG0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_1RB0LD_0RG0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17636_14 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_1LE0RA_1LF0LG_1LG1RC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LE0RD_1RE0LA_1RF0RG_1RG1LC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
