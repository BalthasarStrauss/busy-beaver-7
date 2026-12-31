(* SBC7_17596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17596_00 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RB1RD_1LE0RA_0LC0LF_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LB1LD_1RE0LA_0RC0RF_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_01 : ~halts (TM_from_str "1RB0LD_1LC---_0RC1RA_1LE0RE_1RF0LG_1LA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_0LC1LA_1RE0LE_1LF0RG_1RA0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17596_02 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1RA_1RF0LE_1LF1LC_1LC1LA_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LG1LA_1LF0RE_1RF1RC_1RC1RA_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_03 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LF0RD_1LB1RE_1LA1RG_0LA---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1RF0LD_1RB1LE_1RA1LG_0RA---_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_04 : ~halts (TM_from_str "1RB0LD_1LC0LG_0LF0RD_1LB1RE_1LA0RG_1RB---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_0RF0LD_1RB1LE_1RA0LG_1LB---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_05 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LE1RA_1LB0RE_1RF---_1LA0LC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RE1LA_1RB0LE_1LF---_1RA0RC_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_06 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LE1RA_1LB0RE_1RF---_1LA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1RE1LA_1RB0LE_1LF---_1RA0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_07 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB1LE_1LC0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB1RE_1RC0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17596_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE1LE_1LA0LG_1LD1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE1RE_1RA0RG_1RD1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17596_09 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA0LE_1RB0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA0RE_1LB0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17596_10 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE0LG_1LA0LE_1RB0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE0RG_1RA0RE_1LB0LD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17596_11 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE1LG_1LA0LE_1RB0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE1RG_1RA0RE_1LB0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17596_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RG1LD_0LE0RC_1LF---_1LA0RA_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LG1RD_0RE0LC_1RF---_1RA0LA_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17596_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF0RD_0LG1LE_0LC---_1LA1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF0LD_0RG1RE_0RC---_1RA1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17596_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA1LF_1RB1LE_1LG0RA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA1RF_1LB1RE_1RG0LA_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
