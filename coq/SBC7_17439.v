(* SBC7_17439.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17439) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17439_00 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RD_0LB1LB_1LA0RC_0RA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LD_0RB1RB_1RA0LC_0LA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17439_01 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17439_02 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17439_03 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0RD_1LE0LB_1LF1RE_1RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0LD_1RE0RB_1RF1LE_1LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17439_04 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0LG_1LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0RG_1RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17439_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RG_0LB0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LG_0RB0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17439_06 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LB0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RB0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17439_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LA0RD_0LG1LE_0RB---_0LG1RC_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RA0LD_0RG1RE_0LB---_0RG1LC_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17439_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA1LC_1RE0LG_0LD0LF_0LC1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0LA1RC_1LE0RG_0RD0RF_0RC1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17439_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF---_1RE0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF---_1LE0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17439_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LC_0RE0LB_1RB1LF_0LG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RC_0LE0RB_1LB1RF_0RG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17439_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_0LE0LF_1RA---_1LB0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_0RE0RF_1LA---_1RB0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17439_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1LB_1LE0RE_0LC1RF_0RD0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA1RB_1RE0LE_0RC1LF_0LD0LG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17439_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LE_1LE0RF_0LB0LG_0LA0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RE_1RE0LF_0RB0RG_0RA0LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17439_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LE_1LE0RF_0LB0LG_0LA1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RE_1RE0LF_0RB0RG_0RA1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
