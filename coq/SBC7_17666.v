(* SBC7_17666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17666_00 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1LD_1LA1RD_1LF1RC_---0LG_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1RD_1RA1LD_1RF1LC_---0RG_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17666_01 : ~halts (TM_from_str "1RB0LE_1RC1LC_0RD0RD_1LE1RB_1LF0LA_0LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_0LD0LD_1RE1LB_1RF0RA_0RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17666_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RG_0LB---_1LG0LC_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LG_0RB---_1RG0RC_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17666_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LD_1LE1RB_1LC1LG_---0RG_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RD_1RE1LB_1RC1RG_---0LG_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17666_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17666_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LF_0LG1LE_1LC1RE_0LA0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1RF_0RG1RE_1RC1LE_0RA0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17666_06 : ~halts (TM_from_str "1RB0LF_0LC---_0LF1RD_0RE0RB_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RF1LD_0LE0LB_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17666_07 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD0RD_1RE1LB_1LA1RC_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0LD0LD_1LE1RB_1RA1LC_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17666_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1LD_0RE1LF_1RA0RC_1LG---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1RD_0LE1RF_1LA0LC_1RG---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17666_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1LD_0RE1LF_1RG1RA_1LG---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1RD_0LE1RF_1LG1LA_1RG---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17666_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB0RB_0LA1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB0LB_0RA1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17666_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LA0LD_0LE0RF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RA0RD_0RE0LF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17666_12 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LF1LD_1LE---_1LA0LB_0RG0RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RF1RD_1RE---_1RA0RB_0LG0LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17666_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1LB_1LF0RC_0LG---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0LB_0LE1RB_1RF0LC_0RG---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17666_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LA_0RE1LB_1LF0RC_0LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RA_0LE1RB_1RF0LC_0RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E G C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.
