(* SBC7_16400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16400_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_0RB1LC_0LA0LD_0LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_0LB1RC_0RA0RD_0RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16400_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RG_0RB---_0LA0RA_0LG0LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LG_0LB---_0RA0LA_0RG0RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD---_1LB0RG_1LF0LA_0LB0LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD---_1RB0LG_1RF0RA_0RB0RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD---_1LB0RG_1LF0LA_0LB0LE_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD---_1RB0LG_1RF0RA_0RB0RE_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RC_1LF---_0LB0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_1RB0LC_1RF---_0RB0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RC_1LF1RG_0LB0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_1RB0LC_1RF1LG_0RB0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RC_1RA0LF_---1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_1RB0LC_1LA0RF_---1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16400_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_0LA0RC_0LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_0RA0LC_0RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16400_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0RB_1LE1RA_---0RA_0LG1RF_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1LC_1LB0RC_1LF---_0LB0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD1RC_1RB0LC_1RF---_0RB0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16400_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1LC_1LB0RC_1RA0LF_---1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD1RC_1RB0LC_1LA0RF_---1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16400_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_1LB0RG_0RC0RE_0LA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16400_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_1LB0RG_0RC0RE_0LA0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16400_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_1RE0LB_0LA1RG_0RC0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16400_14 : ~halts (TM_from_str "1RB1LF_0RC1LF_0LC1RD_0RE1RG_1LA0RB_0LA1RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
