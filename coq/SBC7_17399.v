(* SBC7_17399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17399_00 : ~halts (TM_from_str "1RB0LC_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1RG0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1LG0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17399_01 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LG1RD_0RB1LE_0LA0LF_1RD---_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_0RG1LD_0LB1RE_0RA0RF_1LD---_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17399_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_0RG1LE_0RA1LF_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_0LG1RE_0LA1RF_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17399_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LE0RB_1RG1LF_0LA---_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RE0LB_1LG1RF_0RA---_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17399_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RF0LD_1LE1LE_1LF0LG_1LA1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LF0RD_1RE1RE_1RF0RG_1RA1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17399_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RA0LD_1LB1LG_0LF1LE_1RA0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LA0RD_1RB1RG_0RF1RE_1LA0LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17399_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LG_1LA0RC_0RA1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RG_1RA0LC_0LA1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17399_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0RA_1LA1LA_0RG1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0LA_1RA1RA_0LG1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17399_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG1LD_1LE0RA_1LA---_0RA1LA_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG1RD_1RE0LA_1RA---_0LA1RA_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17399_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0LA0RB_0LF0LF_1RA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_0RA0LB_0RF0RF_1LA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17399_10 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LG1RD_1LF1LE_0LF0RE_1LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RG1LD_1RF1RE_0RF0LE_1RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17399_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LE1RD_0LA0RB_0LG0LF_0RE1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_0RE1LD_0RA0LB_0RG0RF_0LE1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17399_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_---1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_---1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01111 d1=11111 d1a=1 *)
Lemma sbc7_17399_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG1LD_1LA0LE_---0LF_1RF0RA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RG1RD_1RA0RE_---0RF_1LF0LA_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01111 d1=11111 d1a=1 *)
Lemma sbc7_17399_14 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG1LD_1LA0LE_---0LF_1RF0RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RG1RD_1RA0RE_---0RF_1LF0LA_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1] [0;1] 15000%N. Qed.
