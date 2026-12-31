(* SBC7_15262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15262_00 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RF_0LF0LG_1LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LF_0RF0RG_1RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15262_01 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_0LE1RF_0LF1LG_1LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_0RE1LF_0RF1RG_1RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15262_02 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1RC0LE_0LF0RA_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1LC0RE_0RF0LA_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15262_03 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1RC0LE_0LF0RC_1LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1LC0RE_0RF0LC_1RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15262_04 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1RD1LE_1LC0LF_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1LD1RE_1RC0RF_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15262_05 : ~halts (TM_from_str "1RB1LA_1LB0RC_1RD1LD_0LE1LE_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_1LD1RD_0RE1RE_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15262_06 : ~halts (TM_from_str "1RB1LA_1LB1LC_1LD1RE_0LE0LF_1LA0RA_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_1RD1LE_0RE0RF_1RA0LA_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15262_07 : ~halts (TM_from_str "1RB1LA_1LB1LC_1LD1RE_0LE0LF_1LA0RA_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1RC_1RD1LE_0RE0RF_1RA0LA_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15262_08 : ~halts (TM_from_str "1RB1LA_1LC0LC_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15262_09 : ~halts (TM_from_str "1RB1LA_1LC0LC_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15262_10 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE0LD_0RB1LG_1RF0LE_0RG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LE0RD_0LB1RG_1LF0RE_0LG---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15262_11 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE0LD_1RC1LE_0LA0RF_0LD0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LE0RD_1LC1RE_0RA0LF_0RD0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15262_12 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE0LD_1RC1LE_0LA0RF_0LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LE0RD_1LC1RE_0RA0LF_0RD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15262_13 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE0LD_1RC1LE_0LA1LF_0RG---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LE0RD_1LC1RE_0RA1RF_0LG---_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15262_14 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RE0LD_0RB1LF_---0RF_0LA0RG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_1LE0RD_0LB1RF_---0LF_0RA0LG_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
