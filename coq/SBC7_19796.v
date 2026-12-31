(* SBC7_19796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19796_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF1LG_1RC0LA_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19796_01 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LF_0LE1RG_1LC0LB_0LG1RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1RF_0RE1LG_1RC0RB_0RG1LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19796_02 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RE_1RC0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19796_03 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_1LE0RE_0LF0LG_1RC1LD_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1LA_1RE0LE_0RF0RG_1LC1RD_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19796_04 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_1LE0RE_0LF0LG_1RC1LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1LA_1RE0LE_0RF0RG_1LC1RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19796_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RA_0RA0LE_0LG0LF_1LE0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LA_0LA0RE_0RG0RF_1RE0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19796_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RA_1LE1LD_1RC0LF_0LC0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LA_1RE1RD_1LC0RF_0RC0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19796_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0LG0LA_1RF0LC_0RC0RB_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19796_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0RA0LE_1RG1LF_0RF0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19796_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE0LA_0RF0LC_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19796_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE0LA_0RF1LE_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19796_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LD_0LA0LG_1LG0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RD_0RA0RG_1RG0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D B [0] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19796_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RE0LD_0LA0LG_1LG0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1LE0RD_0RA0RG_1RG0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19796_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RG0LA_0RF0LC_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19796_14 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RG0LA_0RF1LE_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
