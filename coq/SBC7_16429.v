(* SBC7_16429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16429_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_0LE0RC_0RF---_0LG0LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_0RE0LC_0LF---_0RG0RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_16429_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_1LD0RE_0RC0LF_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_1RD0LE_0LC0RF_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [0] [0;1;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_16429_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_1LD0RE_0RC0LF_0LG0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_1RD0LE_0LC0RF_0RG0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16429_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_1LE0RC_0LA---_0LG0RC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_1RE0LC_0RA---_0RG0LC_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16429_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RD_1LB0RE_1LC0RC_0LG---_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LD_1RB0LE_1RC0LC_0RG---_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16429_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16429_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16429_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16429_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16429_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16429_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LD_0RB1LA_1RB---_0LB0LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RD_0LB1RA_1LB---_0RB0RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16429_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_0LA0RE_0RC0RA_1LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF1RA_0RA0LE_0LC0LA_1RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16429_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_0LA0RE_0RC1LE_1LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF1RA_0RA0LE_0LC1RE_1RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16429_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF1LA_0LA0RE_0RC1LE_1LG---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RF1RA_0RA0LE_0LC1RE_1RG---_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16429_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA0LC_1RE---_1LA0RG_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
