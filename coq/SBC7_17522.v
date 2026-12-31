(* SBC7_17522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17522_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RD_0LE0RA_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LD_0RE0LA_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17522_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RD_0LE0RD_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LD_0RE0LD_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17522_02 : ~halts (TM_from_str "1RB0LB_1LC---_0RD0LB_1RE1LE_1LF0RG_0LG0LA_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0LD0RB_1LE1RE_1RF0LG_0RG0RA_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17522_03 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17522_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA---_0RG0LC_1RE0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA---_0LG0RC_1LE0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17522_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_0RG1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_0LG1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17522_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0LF_1RB1LE_0LA0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC0RF_1LB1RE_0RA0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17522_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0LF_1RB1LE_0LA1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC0RF_1LB1RE_0RA1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_17522_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LG_0RF0LC_1RA1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0LA0RG_0LF0RC_1LA1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17522_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA---_1RF1LD_0RB0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA---_1LF1RD_0LB0LG_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17522_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1LG_0RF0LD_1RB1LF_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_1RE1RG_0LF0RD_1LB1RF_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17522_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA1LB_1RG0RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA1RB_1LG0LF_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17522_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA---_0LF0LA_1RE0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_0LA---_0RF0RA_1LE0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17522_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA---_0LF0LA_1RE0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_0LA---_0RF0RA_1LE0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17522_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF1RD_1LA0LE_---1LD_1RG1LD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF1LD_1RA0RE_---1RD_1LG1RD_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
