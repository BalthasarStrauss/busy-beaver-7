(* SBC7_17876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17876_00 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_1RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_1LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17876_01 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0RF_1RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0LF_1LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17876_02 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LF0LD_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RF0RD_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17876_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LF0LD_0LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RF0RD_0RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17876_04 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LB_0RE1RE_1RF0RC_1LG---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RB_0LE1LE_1LF0LC_1RG---_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17876_05 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17876_06 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17876_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LE_1LE0RA_1LB0LD_0LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RE_1RE0LA_1RB0RD_0RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17876_08 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1LF_0RE0RA_1LF1LG_1RE0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1RF_0LE0LA_1RF1RG_1LE0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17876_09 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RG_1LE0RA_1LB0LD_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1LG_1RE0LA_1RB0RD_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17876_10 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD1RG_1LE0RA_1LB0LD_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD1LG_1RE0LA_1RB0RD_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17876_11 : ~halts (TM_from_str "1RB0RC_0LA0LG_1LD1LB_0RE---_0RF1RE_1LF1LB_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1RD1RB_0LE---_0LF1LE_1RF1RB_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17876_12 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LA_1LE0RA_1LF0LE_1LB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RA_1RE0LA_1RF0RE_1RB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17876_13 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LB_0RE0RA_1RF---_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RB_0LE0LA_1LF---_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17876_14 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LC_0RE0RA_1RF---_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RC_0LE0LA_1LF---_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
