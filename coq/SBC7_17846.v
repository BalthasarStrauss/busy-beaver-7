(* SBC7_17846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17846_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_1LE0RC_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD1RC_1RE0LC_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_17846_01 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LC1RD_0RA0LE_1LB1LF_0LD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RC1LD_0LA0RE_1RB1RF_0RD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17846_02 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0RE_1LD1LE_0LA0LF_0RE---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0LE_1RD1RE_0RA0RF_0LE---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17846_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RA_0LE0LD_0LA0LF_1RA1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LA_0RE0RD_0RA0RF_1LA1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17846_04 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RE1LD_0LF0LC_0RB0LG_---1RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_1LE1RD_0RF0RC_0LB0RG_---1LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17846_05 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RB1LB_1LA1LE_1RF1RB_1RC0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_0LB1RB_1RA1RE_1LF1LB_1LC0LE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_17846_06 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LE0RD_0RE1RD_0RF1LB_1LB0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1RE0LD_0LE1LD_0LF1RB_1RB0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17846_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF0LD_1LE1LA_0LC1LC_0RD0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LF0RD_1RE1RA_0RC1RC_0LD0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17846_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RG0LD_1LE1LA_0RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LG0RD_1RE1RA_0LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17846_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1LD_1LE1LF_0RD0LD_0LB0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1RD_1RE1RF_0LD0RD_0RB0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17846_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE0LD_1LE1LA_0RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LE0RD_1RE1RA_0LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17846_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE0LD_1LE1RG_0LB0LF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LE0RD_1RE1LG_0RB0RF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_17846_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF0LD_1LE0LA_1LA0RE_1RA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF0RD_1RE0RA_1RA0LE_1LA1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;1;1] [0] [0;0;1;0;0;0] [1;0;1;0;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17846_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RF0LD_1RE1LA_0RD---_1LD1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_1LF0RD_1LE1RA_0LD---_1RD1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17846_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0LD_0LE---_1LF0RC_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LA0RD_0RE---_1RF0LC_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
