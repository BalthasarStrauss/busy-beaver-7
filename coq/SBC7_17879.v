(* SBC7_17879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17879_00 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RD0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LD0RG_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17879_01 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0LE_1LE0RA_1LB0LD_1LG1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0RE_1RE0LA_1RB0RD_1RG1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17879_02 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1LB_1RE1RD_1LC0LA_0LC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1RB_1LE1LD_1RC0RA_0RC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17879_03 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE1RA_1LG0LF_1LB1LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE1LA_1RG0RF_1RB1RG_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17879_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE1RA_1LG0LF_1LB1RF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE1LA_1RG0RF_1RB1LF_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_17879_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LG_0LE0RA_1LB0RF_1RE0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RG_0RE0LA_1RB0LF_1LE0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;1;0] [0] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17879_06 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LG_0LE1RF_---1LB_1RC0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RG_0RE1LF_---1RB_1LC0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17879_07 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LG_1LE1RB_0RB0LF_1LC---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RG_1RE1LB_0LB0RF_1RC---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17879_08 : ~halts (TM_from_str "1RB0RC_0LA1RD_1RD0LB_1LE0RG_1LC0LF_0LE---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LD_1LD0RB_1RE0LG_1RC0RF_0RE---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17879_09 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD---_1LE1RA_1LG0LF_1LB0RD_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_1LD---_1RE1LA_1RG0RF_1RB0LD_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17879_10 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LE_1LE0RA_1LF0LD_0LA0LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_1LD0RE_1RE0LA_1RF0RD_0RA0RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17879_11 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LE_1LE0RA_1LF0LD_0LA0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_1LD0RE_1RE0LA_1RF0RD_0RA0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17879_12 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LE_1LE0RA_1LF0LD_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_1LD0RE_1RE0LA_1RF0RD_0RA0RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17879_13 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1RD_1LE0RA_1LG1LF_0LC0RC_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD1LD_1RE0LA_1RG1RF_0RC0LC_1LC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17879_14 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1RD_1LE0RA_1LG1LF_0LC0RC_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_0RD1LD_1RE0LA_1RG1RF_0RC0LC_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
