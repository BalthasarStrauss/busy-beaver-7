(* SBC7_16274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16274_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_---0LG_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_---0RG_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16274_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_---0LG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_---0RG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16274_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16274_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_1LG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_1RG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16274_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_1LG0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_1RG0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16274_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LG0LF_0RD0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RG0RF_0LD0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16274_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LG0LF_1LD0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RG0RF_1RD0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16274_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RE_1LF0RC_0LG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LE_1RF0LC_0RG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16274_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RE_1LF0RC_0LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LE_1RF0LC_0RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16274_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LB0RE_1LF0RC_0LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RB0LE_1RF0LC_0RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16274_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RC_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LC_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16274_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RC_0LF0RC_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LC_0RF0LC_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16274_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RC_0LF1LG_0RB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LC_0RF1RG_0LB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16274_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RC_0LF1LG_0RD0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LC_0RF1RG_0LD0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16274_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
