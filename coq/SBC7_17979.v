(* SBC7_17979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17979_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17979_01 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RF1LD_1LE0RB_0LC1RG_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LF1RD_1RE0LB_0RC1LG_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17979_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_0LF0RA_1RC0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_0RF0LA_1LC0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17979_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RA_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LA_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17979_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0RD_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0LD_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17979_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LA_1LE1LG_1LF0RC_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RA_1RE1RG_1RF0LC_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17979_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LC_1LE1LG_1LF0RC_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RC_1RE1RG_1RF0LC_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17979_07 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LE1RD_0RC---_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RE1LD_0LC---_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17979_08 : ~halts (TM_from_str "1RB0LE_0LC0RE_0RF1LD_1RE---_1LG0RC_0LG1LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0LF1RD_1LE---_1RG0LC_0RG1RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17979_09 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LD1RC_1LA0LD_1LD1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RD1LC_1RA0RD_1RD1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17979_10 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE1LD_0RB---_0LF1RG_1RG1LC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE1RD_0LB---_0RF1LG_1LG1RC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17979_11 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17979_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RF1LD_1LE1LG_0LC1RF_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LF1RD_1RE1RG_0RC1LF_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17979_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LC_1LD1LG_1RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RC_1RD1RG_1LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17979_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_0LA1RD_1LA0LG_1LD0RF_1RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0RA1LD_1RA0RG_1RD0LF_1LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
