(* SBC7_17432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_17432_00 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RB1LD_1LE0RA_1LF---_1LG1LF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LB1RD_1RE0LA_1RF---_1RG1RF_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17432_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_0RA1RD_1LF1LE_0RA0LD_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_0LA1LD_1RF1RE_0LA0RD_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC0LG_0RA0LF_1RB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC0RG_0LA0RF_1LB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_17432_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17432_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1LG_1RA0LF_0LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0LA0RD_1RE1RG_1LA0RF_0RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE0LD_0LC0LG_1LA1LG_0RA0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1RE0RD_0RC0RG_1RA1RG_0LA0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_17432_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LE0LD_0RC---_0LF0RB_1RD1LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0RE0RD_0LC---_0RF0LB_1LD1RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17432_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LE0LD_0RC---_0LF1RB_1RD1LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0RE0RD_0LC---_0RF1LB_1LD1RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17432_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RB1LD_1LE1LE_1LF1RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LB1RD_1RE1RE_1RF1LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0LC---_0LF0LA_0RG0RF_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RE0RD_0RC---_0RF0RA_0LG0LF_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17432_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE0LD_0LC---_0LF1LG_0RA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE0RD_0RC---_0RF1RG_0LA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17432_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE0LD_0LC---_1LF0LF_1RB0RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE0RD_0RC---_1RF0RF_1LB0LG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17432_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
