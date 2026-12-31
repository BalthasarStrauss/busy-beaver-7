(* SBC7_14149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14149_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_0RD0LF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_0LD0RF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14149_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_0RD1LF_1LG0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_0LD1RF_1RG0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14149_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_0RD1LF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_0LD1RF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14149_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_1LB1LF_1LG0RD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_1RB1RF_1RG0LD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14149_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE0RG_1LB1LF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1RE0LG_1RB1RF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_14149_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1LE1RF_1RD0LF_0RG1LC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F A [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14149_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_1LF0RE_0LG1LB_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_1RF0LE_0RG1RB_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14149_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RD_1RE0LA_1LF1RF_0LG1LB_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LD_1LE0RA_1RF1LF_0RG1RB_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14149_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_0LE1RG_1RB1LC_0LE1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_0RE1LG_1LB1RC_0RE1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14149_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RG_0LA0LD_0LB1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LG_0RA0RD_0RB1LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14149_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0RG_0LA0LD_1LD1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0LG_0RA0RD_1RD1LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14149_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RC_0RE0RF_0LA1LF_0LG0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LC_0LE0LF_0RA1RF_0RG0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14149_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RC_0RE0RF_1RE1LF_0LG0LA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LC_0LE0LF_1LE1RF_0RG0RA_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14149_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0LE_0RG0LF_1RC1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14149_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RE_0LE0RA_0RG1RC_1LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
