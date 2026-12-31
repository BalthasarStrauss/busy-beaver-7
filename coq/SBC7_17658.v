(* SBC7_17658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LF1LE_1RC0LC_1RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RF1RE_1LC0RC_1LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LF1LE_1RC1LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RF1RE_1LC1RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LB_1LG0LF_0LA1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RB_1RG0RF_0RA1RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17658_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LC_0LG0LF_0LA1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RC_0RG0RF_0RA1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LC_1LG0LF_0LA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RC_1RG0RF_0RA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17658_05 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_06 : ~halts (TM_from_str "1RB0LE_0LC---_1LA1RD_1LE0RB_1LG0RF_0LA1RC_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA1LD_1RE0LB_1RG0LF_0RA1LC_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_07 : ~halts (TM_from_str "1RB0LE_0LC0LE_1LB0RD_1RC0RB_1LF---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RE_1RB0LD_1LC0LB_1RF---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17658_08 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LG_1LB0RA_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RG_1RB0LA_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17658_09 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE0RD_1LA1LB_0LF0RC_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LC_1RE0LD_1RA1RB_0RF0LC_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17658_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17658_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0LG_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0RG_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_17658_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_0RC0RA_1LF0LG_1LA1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_0LC0LA_1RF0RG_1RA1RF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17658_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LC_1LE0RC_1LF0LG_1LA1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RC_1RE0LC_1RF0RG_1RA1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17658_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RB1LC_1LE0RC_1LF0LG_1LA1LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LB1RC_1RE0LC_1RF0RG_1RA1RF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
