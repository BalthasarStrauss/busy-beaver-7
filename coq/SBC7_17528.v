(* SBC7_17528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17528_00 : ~halts (TM_from_str "1RB0LC_1LC0RC_0LG0RD_0RE1LD_0LA0LF_0RB---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_0RG0LD_0LE1RD_0RA0RF_0LB---_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17528_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_1LA0RE_1RD0RE_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_1RA0LE_1LD0LE_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17528_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17528_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17528_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17528_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17528_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0LB_1LA1RG_0RA1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0RB_1RA1LG_0LA1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17528_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1LD_1LE0RA_1LA0RC_0RG1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1RD_1RE0LA_1RA0LC_0LG1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17528_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LC---_0LF0LA_1RG0RA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RC---_0RF0RA_1LG0LA_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17528_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_0RB1LA_1RC0LF_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE1LD_0LB1RA_1LC0RF_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17528_10 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RB0LD_1LB1LA_---0RF_1LG1RF_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_1LB0RD_1RB1RA_---0LF_1RG1LF_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17528_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LD_0RE1LA_1RC0LF_0LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RD_0LE1RA_1LC0RF_0RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17528_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LD_0RE1LA_1RC0LF_0LG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RD_0LE1RA_1LC0RF_0RG---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17528_13 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA1LF_0RG---_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA1RF_0LG---_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17528_14 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0RF0LF_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0LF0RF_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
