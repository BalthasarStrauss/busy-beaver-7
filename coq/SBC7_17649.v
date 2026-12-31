(* SBC7_17649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17649_00 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA0LD_0LE0RB_1LA1LF_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA0RD_0RE0LB_1RA1RF_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17649_01 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC0RE_1LF1LE_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC0LE_1RF1RE_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17649_02 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC0RE_1RC1LF_1LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC0LE_1LC1RF_1RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17649_03 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA1LF_1RG---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA1RF_1LG---_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17649_04 : ~halts (TM_from_str "1RB0LC_1LC1RC_1RD0RA_1LE1RB_1LF0LF_1LA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_1LD0LA_1RE1LB_1RF0RF_1RA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17649_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG1LD_1RE0LF_1LA0RE_0LG0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1LG1RD_1LE0RF_1RA0LE_0RG0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17649_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1RC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1LC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17649_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_1LE1RD_0LF1LA_1RE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_1RE1LD_0RF1RA_1LE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17649_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE0LD_1LB1LG_0RF0RB_1RB0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE0RD_1RB1RG_0LF0LB_1LB0RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17649_09 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LE_1LE1RB_0LF0RG_0LA0LG_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RE_1RE1LB_0RF0LG_0RA0RG_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17649_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1LE0LD_0LA0LG_1LG0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1RE0RD_0RA0RG_1RG0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D B [0] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17649_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_0LD0RE_1LB0LD_1RF1LB_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_0RD0LE_1RB0RD_1LF1RB_1LG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17649_12 : ~halts (TM_from_str "1RB0LC_1RC0LD_0RD0RF_0LE1LG_1LA---_0RB0RC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_0LD0LF_0RE1RG_1RA---_0LB0LC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17649_13 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RD_0RB1LE_1LF0LF_0LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LD_0LB1RE_1RF0RF_0RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17649_14 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD1RD_0RB1LE_0LD1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RD1LD_0LB1RE_0RD1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
