(* SBC7_17865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17865_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LC1LF_---0RA_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RC1RF_---0LA_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17865_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LC1LF_---0RA_0RE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LE0RD_1RC1RF_---0LA_0LE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17865_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE1LE_0LF0LG_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE1RE_0RF0RG_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17865_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1LA1LE_0LG0LF_1LD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1RA1RE_0RG0RF_1RD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17865_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG0LD_1RA1LE_0LG0LF_1LD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LG0RD_1LA1RE_0RG0RF_1RD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17865_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA0LD_1LE---_1RA0LG_0LA1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LA0RD_1RE---_1LA0RG_0RA1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17865_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA1LD_1LE0LG_0LB0LD_0LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LA1RD_1RE0RG_0RB0RD_0RA1LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17865_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA1LD_1LE1LG_0LB0LD_0LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LA1RD_1RE1RG_0RB0RD_0RA1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17865_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RB1LD_1LE1LG_0LB0LD_0LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LB1RD_1RE1RG_0RB0RD_0RA1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17865_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RF1LD_1LE0LG_0LB0LD_0LA1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LF1RD_1RE0RG_0RB0RD_0RA1LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17865_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE---_0LF0LG_1RE1LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE---_0RF0RG_1LE1RA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17865_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1RC_0LF0LG_1LA1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1LC_0RF0RG_1RA1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17865_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_0LC1LF_1LD---_0LG0LE_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_0RC1RF_1RD---_0RG0RE_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17865_13 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0LE_1RE0LG_1LF1RC_1LG0LF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_0LD0RE_1LE0RG_1RF1LC_1RG0RF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17865_14 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RG_1LE0LD_0LF0LF_1RB0LA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LG_1RE0RD_0RF0RF_1LB0RA_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
