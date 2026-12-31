(* SBC7_16501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16501_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA0LF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA0RF_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16501_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA1LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA1RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16501_02 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LF0LF_0LA0LF_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RF0RF_0RA0RF_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16501_03 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LF0LF_0LA1LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RF0RF_0RA1RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_16501_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LA_0LA0LA_1RE0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_16501_05 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LA_0LA0LC_1RD0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_16501_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LA_0LA0RA_1RD0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_16501_07 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RF_1LE0LA_0LA1RD_1RD0RB_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_16501_08 : ~halts (TM_from_str "1RB1LG_0RC---_1LB0RD_0RE0RF_1LE0LF_0LA0LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB0LD_0LE0LF_1RE0RF_0RA0RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16501_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LB1RD_0RE0LG_1RF0RB_1LD1RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16501_10 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RA_0RE0LC_1LF1RD_0LA0LF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LA_0LE0RC_1RF1LD_0RA0RF_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16501_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RB_1RE0LA_0RA0RF_1LG1RA_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16501_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0RE0RF_0LF1LF_0LA0LE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0LE0LF_0RF1RF_0RA0RE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16501_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0RE0RF_0LF1LF_0LA0LE_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0LE0LF_0RF1RF_0RA0RE_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16501_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0LE0LB_0RF1LC_0LA1RF_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0RE0RB_0LF1RC_0RA1LF_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
