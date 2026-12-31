(* SBC7_19805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19805_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RD0LA_0LB1LG_0RF0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LD0RA_0RB1RG_0LF0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19805_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LG_0RC0RE_0LB0LF_0RC---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RG_0LC0LE_0RB0RF_0LC---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19805_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RA_---0LA_0LF0RB_0RB1LD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_---0LA_0LB0RG_0LA1RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_---0RA_0RB0LG_0RA1LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_---0LA_0LB0RG_0LA1RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_---0RA_0RB0LG_0RA1LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19805_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_1LE0RB_0LA0LF_---0LG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19805_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RC_1LE0RB_0LA0LF_---0LG_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_0RF0LE_0RG1LF_1LA0RE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_08 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_0RF0LE_0RG1LF_1LA0RE_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_09 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_0RG0LE_0RF0LE_1LG1RD_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_1LA0RE_0RF0LE_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_11 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_1LA0RE_0RF1LD_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RG_1LA0RE_0RC0LF_0RC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_13 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RG_1LA0RE_0RC1LF_0RG---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19805_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RG_1LA0RE_0RC1LF_1LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
