(* SBC7_17400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17400_00 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1LG---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1RG---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17400_01 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RF0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LF0RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17400_02 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LG---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17400_03 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17400_04 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LF_1RC1LD_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RF_1LC1RD_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17400_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1LE1LF_1RB1LG_1LG0RE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_---0RD_1RE1RF_1LB1RG_1RG0LE_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17400_06 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LE1RD_0LA0RB_0LF0RC_1RA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RE1LD_0RA0LB_0RF0LC_1LA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17400_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LE1RD_0LA0RB_1RC0LF_1RG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_0RE1LD_0RA0LB_1LC0RF_1LG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17400_08 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RG_1LE0LD_1RF0LA_1LD0RG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RD0LG_1RE0RD_1LF0RA_1RD0LG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17400_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RB_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LB_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17400_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LB_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17400_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF0RC_0RG---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF0LC_0LG---_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17400_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF1LF_0RG---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF1RF_0LG---_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17400_13 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1LF_0LA0RE_0LF1RG_1LB1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1RF_0RA0LE_0RF1LG_1RB1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17400_14 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1LF_0LA0RE_1LF1RG_0RA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RB1RF_0RA0LE_1RF1LG_0LA1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
