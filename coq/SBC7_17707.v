(* SBC7_17707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_00 : ~halts (TM_from_str "1RB0LC_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_01 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LE1RB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RE1LB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_02 : ~halts (TM_from_str "1RB0LC_0LC1LG_0LF1RD_0RE---_1LC0RB_0RA1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_0RF1LD_0LE---_1RC0LB_0LA1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17707_03 : ~halts (TM_from_str "1RB0LC_0LC1LG_0RF0LD_0LE0RC_1LB---_1RG0LB_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_0LF0RD_0RE0LC_1RB---_1LG0RB_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17707_04 : ~halts (TM_from_str "1RB0LC_0LC1RC_0LF1RD_0RE---_1LC1RB_1RA1LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LC_0RF1LD_0LE---_1RC1LB_1LA1RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17707_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RE_1RC1LF_1LC0LA_0LA1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LE_1LC1RF_1RC0RA_0RA1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1RE_0RE0LG_1LB1LF_0LG0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD1LE_0LE0RG_1RB1RF_0RG0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17707_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0LE_1RE1LF_1LE1LD_1LA0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0RE_1LE1RF_1RE1RD_1RA0LF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_1LF1LA_1RG---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_1RF1RA_1LG---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_09 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0LF_0RD1RE_1LF0RE_0LB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0RF_0LD1LE_1RF0LE_0RB1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17707_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1LB1LE_1RF0RG_1LF0RE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1RB1RE_1LF0LG_1RF0LE_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17707_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD0LD_1LB1LE_1RF0RG_1RC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD0RD_1RB1RE_1LF0LG_1LC0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17707_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_0RB1LE_1RF0RA_1RG0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_0LB1RE_1LF0LA_1LG0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17707_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1RF1LE_1RF0RA_1RG0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1LF1RE_1LF0LA_1LG0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17707_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_0LA1RE_0RF0RA_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LG_0RA1LE_0LF0LA_1LB0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
