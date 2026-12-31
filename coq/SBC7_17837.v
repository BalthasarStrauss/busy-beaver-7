(* SBC7_17837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17837_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RF0LD_1LA0RB_0LC1LG_1RB1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LF0RD_1RA0LB_0RC1RG_1LB1LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17837_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17837_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LD_1LE0LD_1LF---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RD0RD_1RE0RD_1RF---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17837_03 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RE1LD_0LC---_0RF0LG_1LG1RE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1LE1RD_0RC---_0LF0RG_1RG1LE_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17837_04 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LA1LD_1LC0LF_1RE0RA_0LA0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_1RA1RD_1RC0RF_1LE0LA_0RA0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17837_05 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_1LG0RB_1LD1LF_0LE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_1RG0LB_1RD1RF_0RE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17837_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LG1RD_0RB1LA_1LF0LC_1RB1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RG1LD_0LB1RA_1RF0RC_1LB1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17837_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE0LG_0LC1LC_0LF0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE0RG_0RC1RC_0RF0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17837_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RA_1LA1RG_1LF1LB_1RC0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LA_1RA1LG_1RF1RB_1LC0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17837_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RG_1LF1LE_1LA0LD_0RC0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LG_1RF1RE_1RA0RD_0LC0LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17837_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1LA0LF_1LD1LD_0LA0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LG_1RA0RF_1RD1RD_0RA0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17837_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LG_0RA1LA_0LF0LC_1LA0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RG_0LA1RA_0RF0RC_1RA0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17837_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LA1LE_0RG0LC_---0RA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RA1RE_0LG0RC_---0LA_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17837_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17837_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RD_1LA1RD_1LF1RC_---0LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1LD_1RA1LD_1RF1LC_---0RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
