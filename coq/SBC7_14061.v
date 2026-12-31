(* SBC7_14061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14061_00 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1LB_1LB1RE_1RF0LC_0RG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14061_01 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1LG_1LE0RB_1LF1LC_0LA1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1RG_1RE0LB_1RF1RC_0RA1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14061_02 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1LG_1LE0RB_1LF1LC_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1RG_1RE0LB_1RF1RC_0RA1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14061_03 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RE_0LG1RB_0LG1LF_0RC---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LE_0RG1LB_0RG1RF_0LC---_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14061_04 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RF_0RE1LB_1LC0RC_0LC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14061_05 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD1RF_1LB1RE_0LG0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14061_06 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0LF_1LE1RG_0LB0RF_0RC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14061_07 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD0RA_1RE0LF_1RF1RG_1LD1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14061_08 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1LE_1LE1RF_0LB0RG_1RA---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14061_09 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RD_1LE1RG_0LB0RF_0RC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14061_10 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1LD_0LA0RD_0LF0RD_1LG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1RD_0RA0LD_0RF0LD_1RG1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14061_11 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1LD_0LA0RD_0LF1LB_1LG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1RD_0RA0LD_0RF1RB_1RG1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14061_12 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1LD_0LA0RD_0LF1RB_1LG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1RD_0RA0LD_0RF1LB_1RG1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14061_13 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LB1LD_0LA0RD_0LF1RG_1LG1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RB1RD_0RA0LD_0RF1LG_1RG1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14061_14 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RA_1RF0LA_0RD0RF_0LB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
