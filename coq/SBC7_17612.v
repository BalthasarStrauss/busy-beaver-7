(* SBC7_17612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE0RE_0LA0RB_1LG---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE0LE_0RA0LB_1RG---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_17612_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RA0LE_0RC0RF_0LC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LA0RE_0LC0LF_0RC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1RG_1RB0RE_1LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1LG_1LB0LE_1RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RB_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LB_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA0RF_1RB0LA_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA0LF_1LB0RA_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17612_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA0LG_1RB1LG_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA0RG_1LB1RG_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17612_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RF0LA_1RB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0RG_0LF0RA_1LB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RF0LF_1RB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0RG_0LF0RF_1LB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RA_0RF0LA_0LG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LA_0LF0RA_0RG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RA_0RF0LA_1LE1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LA_0LF0RA_1RE1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RA_0RF0LA_1LG1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LA_0LF0RA_1RG1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17612_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0RG_0RF0LG_1LE1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0LG_0LF0RG_1RE1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17612_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0LB1LC_1LF0RC_0LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0LD_0RB1RC_1RF0LC_0RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
