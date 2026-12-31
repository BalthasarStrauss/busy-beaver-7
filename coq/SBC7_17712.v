(* SBC7_17712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0RE_0RF0LG_1RC1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0LE_0LF0RG_1LC1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0RE_1RF0LG_0LD0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0LE_1LF0RG_0RD0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LE0RD_1RB1LC_1LF0RF_1RC0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RE0LD_1LB1RC_1RF0LF_1LC0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_03 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_0RG1LE_0RA1LF_0LD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_0LG1RE_0LA1RF_0RD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17712_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LE0RB_0RG1LF_0LA---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RE0LB_0LG1RF_0RA---_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1RG1LE_0RA1LF_0LD1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1LG1RE_0LA1RF_0RD1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17712_06 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LF0RD_0RG0LE_0RB---_1RE1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RF0LD_0LG0RE_0LB---_1LE1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17712_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LB_1LA1LD_1LF1RF_1RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RB_1RA1RD_1RF1LF_1LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17712_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RA1LD_0LC1LG_0LF1LF_1RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0LA1RD_0RC1RG_0RF1RF_1LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17712_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17712_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LB_1LA0LG_0RA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RB_1RA0RG_0LA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17712_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LG_1LA1LA_0RA1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RG_1RA1RA_0LA1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17712_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0RA_1LA1LA_0RG1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0LA_1RA1RA_0LG1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17712_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG1LD_1LE0LB_1LA---_0RA1LA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG1RD_1RE0RB_1RA---_0LA1RA_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17712_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG1LD_1LE0RA_1LA---_0RA1LA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG1RD_1RE0LA_1RA---_0LA1RA_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
