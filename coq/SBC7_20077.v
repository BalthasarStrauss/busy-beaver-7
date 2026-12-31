(* SBC7_20077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20077_00 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RG_1LE0RC_1LF---_1LG0RD_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20077_01 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LA1RD_0RC1LE_0LF0LB_---0LG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RA1LD_0LC1RE_0RF0RB_---0RG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20077_02 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LA1RD_0RC1RG_0LF0LB_---0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RA1LD_0LC1LG_0RF0RB_---0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20077_03 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD0RB_1RE0LC_---1RF_1RG0LG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20077_04 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD1RG_0LB1RB_0LG0LF_0RG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RD1LG_0RB1LB_0RG0RF_0LG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20077_05 : ~halts (TM_from_str "1RB1RC_0LA1LF_0LD0LF_1LB0RE_1RD1LE_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_0RD0RF_1RB0LE_1LD1RE_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20077_06 : ~halts (TM_from_str "1RB1RC_0LA1LF_0LD0LF_1LB0RE_1RD1LE_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_0RD0RF_1RB0LE_1LD1RE_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20077_07 : ~halts (TM_from_str "1RB1RC_0LA1LF_1LD1RG_0LB0LE_0RA---_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1RD1LG_0RB0RE_0LA---_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20077_08 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD---_1LE0RA_1LF0LE_0LA0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1LD---_1RE0LA_1RF0RE_0RA0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20077_09 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD---_1LE0RA_1LF0LE_0LA0LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1LD---_1RE0LA_1RF0RE_0RA0RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_20077_10 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD---_1RE0RD_1LB1RG_1RB0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20077_11 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_1LF0LE_0RC---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_1RF0RE_0LC---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20077_12 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_0RE0LF_1LF1RD_0LB0RC_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD---_0LE0RF_1RF1LD_0RB0LC_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20077_13 : ~halts (TM_from_str "1RB1RC_0LA1RD_0RD0LF_1RE0RG_1LC1RC_1LA1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20077_14 : ~halts (TM_from_str "1RB1RC_0LA1RD_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
