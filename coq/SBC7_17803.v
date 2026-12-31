(* SBC7_17803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17803_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RE_1LB---_0LF0LA_0RF1LA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0LE_1RB---_0RF0RA_0LF1RA_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17803_01 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE1LE_1RA1LF_0LD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE1RE_1LA1RF_0RD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_17803_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1RB_1LE1LF_0RB1LD_0LD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1LB_1RE1RF_0LB1RD_0RD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17803_03 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17803_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0LE0LD_0LA0LF_1RA1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0RE0RD_0RA0RF_1LA1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17803_05 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LE_0RE0LF_1LG1RF_0RD1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RE_0LE0RF_1RG1LF_0LD1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17803_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LF_0RE1LE_0LA0RF_1LG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RF_0LE1RE_0RA0LF_1RG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17803_07 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RG1LD_0LE---_0LF0RA_1LA1LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0LC_0LG1RD_0RE---_0RF0LA_1RA1RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17803_08 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LA0LD_0LA1RE_0RF---_1RC0RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_1RA0RD_0RA1LE_0LF---_1LC0LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17803_09 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LD1LA_1LE1RD_0RD0LF_1LC1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RB_1RD1RA_1RE1LD_0LD0RF_1RC1LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17803_10 : ~halts (TM_from_str "1RB0LG_1LC0LC_0LA1RD_0LG0LE_1LA0RF_1RE0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RC_0RA1LD_0RG0RE_1RA0LF_1LE0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17803_11 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17803_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD1RC_1LA1RE_1LF0LF_1LB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD1LC_1RA1LE_1RF0RF_1RB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17803_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE1LA_1RF0LF_0LC1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE1RA_1LF0RF_0RC1LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17803_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE1RD_1LF0RB_1RB0LD_0LA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE1LD_1RF0LB_1LB0RD_0RA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
