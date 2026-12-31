(* SBC7_13408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13408_00 : ~halts (TM_from_str "1RB0LC_0LC1LE_0RF1RD_1LB1LB_0LD1LF_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RE_0LF1LD_1RB1RB_0RD1RF_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_01 : ~halts (TM_from_str "1RB0LC_0LC1LF_0LE0RD_1LC---_1RA1LG_0LE0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0RE0LD_1RC---_1LA1RG_0RE0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13408_02 : ~halts (TM_from_str "1RB0LC_0LC1LF_0RD1LB_1LC1RE_1LC1RC_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0LD1RB_1RC1LE_1RC1LC_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13408_03 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE0RG_1RA1RC_0RF0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13408_04 : ~halts (TM_from_str "1RB0LC_0LC1LG_0RF1LD_0LE0LA_1LB0RF_1RE1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_0LF1RD_0RE0RA_1RB0LF_1LE1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13408_05 : ~halts (TM_from_str "1RB0LC_0LC1LG_0RF1RD_0RE0RB_0LF1RC_1LA0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13408_06 : ~halts (TM_from_str "1RB0LC_0LC1LG_1RD1LD_0LE0LA_1LB0RF_1RE1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_1LD1RD_0RE0RA_1RB0LF_1LE1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_07 : ~halts (TM_from_str "1RB0LC_0LC1LG_1RG1LD_0LE0RB_1RF0LB_1LA---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_1LG1RD_0RE0LB_1LF0RB_1RA---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13408_08 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LD1LB_1RE1RB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13408_09 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LD1LB_1RE1RG_0RF---_0RG0RE_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_10 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_11 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RF0RD_0LE---_1LB1RC_0RE1LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_12 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RF0RD_0LE0RF_1LB1RC_0RE1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_13 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RF0RD_0LE0RF_1LB1RC_0RE1LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13408_14 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RF0RD_0LE0RG_1LB1RC_0RE0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
