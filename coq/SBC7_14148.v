(* SBC7_14148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14148_00 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LD_0RE1LF_1LF1RF_1RG1RB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14148_01 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RF_0RE1LF_1LC1LB_1RG1RB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14148_02 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RF_0RE1LF_1LC1RF_1RG1RB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14148_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0LD0RE_0LA1LF_0LG0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0RD0LE_0RA1RF_0RG0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14148_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RC0RE_1RE1LF_0LG0LA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LC0LE_1LE1RF_0RG0RA_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_14148_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RE1LE_0LA0LD_1LB1LG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LE1RE_0RA0RD_1RB1RG_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [1;0;1] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_14148_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RE1LE_0LA0LD_1LB1LG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LE1RE_0RA0RD_1RB1RG_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D F [0] [0] [1;0;1] [0] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14148_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LA_0RD1RE_1LA0RG_1LC0LB_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14148_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LA_0RD1RE_1LA0RG_1LC0LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14148_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LD_0LE1LD_1RE1RF_1RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_14148_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LF_1LE0LG_0RA1LD_1RE1LE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RF_1RE0RG_0LA1RD_1LE1RE_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14148_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RA_1LD1RE_1LA0RD_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LA_1RD1LE_1RA0LD_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14148_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RC_0RE1LG_1RC1LF_0LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LC_0LE1RG_1LC1RF_0RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14148_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RC_1RD0RE_1LF0LA_0LG0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LC_1LD0LE_1RF0RA_0RG0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14148_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_0RD0LF_1LG0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_0LD0RF_1RG0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
