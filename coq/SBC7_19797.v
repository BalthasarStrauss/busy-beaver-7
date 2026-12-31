(* SBC7_19797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19797_00 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RF0LA_0RE0LC_1RC0RB_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19797_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RB_0LF1RE_0LG0RC_0LA0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LB_0RF1LE_0RG0LC_0RA0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19797_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RB_0LF1RE_0LG0RC_0LA0RD_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LB_0RF1LE_0RG0LC_0RA0LD_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19797_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RB_0LF1RE_0LG0RC_1RD0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LB_0RF1LE_0RG0LC_1LD0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_19797_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LF_0LA0RD_1LG1LF_0RB0LA_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RF_0RA0LD_1RG1RF_0LB0RA_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19797_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RB_0LA0RG_1RF1RE_0LG0LG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19797_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_1LE1RG_0LF0RA_0LA1LE_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19797_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RC_1LE1RG_0LF0RA_0LA1RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19797_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RD_1RE1RC_1RF0LA_0RG1LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19797_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1LC_0LA1RF_1RA0LA_1RE0RG_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19797_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RC_1LE0RF_1LB0LF_1RC1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19797_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_0LE0RC_1LE0LF_0LA1RE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_19797_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LE1RG_1LF0RA_0LB0RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD---_1RE1LG_1RF0LA_0RB0LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;1] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19797_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0LE_1LE1RA_0LB0RF_0RG1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19797_14 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0LF_1LE1RA_0LB0LG_0RB0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
