(* SBC7_8354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8354_00 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_0LA1RF_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8354_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA1RE_0LF0LG_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA1LE_0RF0RG_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=00 qR=11 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8354_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA1RE_0RC1RF_---1LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA1LE_0LC1LF_---1RG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D D A [0;0] [1;1] [1;0] [1;1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8354_03 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RD_0LA1RB_0LG0LF_0LG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LD_0RA1LB_0RG0RF_0RG---_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat D F C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8354_04 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RE_0LA0RF_0LA1LB_0RB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LE_0RA0LF_0RA1RB_0LB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8354_05 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD0RE_0LA0RB_0RF1LB_0LG1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD0LE_0RA0LB_0LF1RB_0RG1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat E G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8354_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0RF1LB_0LD0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0LF1RB_0RD0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0;0] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=00 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8354_07 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RE_0LA0LE_0LA1LF_0RB---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LE_0RA0RE_0RA1RF_0LB---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0;0] [0;0] [1;0] [0;0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8354_08 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD0RF_0RB0LG_1RB0LA_0LE1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD0LF_0LB0RG_1LB0RA_0RE1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8354_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1RF_0RE0LD_0LF0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=011001 *)
Lemma sbc7_8354_10 : ~halts (TM_from_str "1RB1LD_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [0;1;0;0;1;0] [0;1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8354_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8354_12 : ~halts (TM_from_str "1RB1LD_1LC1LF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1;1] [0;0] [0;1] [0;0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8354_13 : ~halts (TM_from_str "1RB1LD_1LC1LF_---0LD_1RE1LG_1RB0LC_0LD0RF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_---0RD_1LE1RG_1LB0RC_0RD0LF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8354_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_1RG1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
