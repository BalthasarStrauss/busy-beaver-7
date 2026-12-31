(* SBC7_14826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14826_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0LA0RF_1RE1LF_0RC0LC_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0RE1LB_0LC1LF_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0RE1LB_0LC1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_03 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0RE1RG_0LC1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14826_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LD_0LE0RA_1RB0LF_1LG1LG_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RD_0RE0LA_1LB0RF_1RG1RG_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14826_05 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0LG_1RF1RB_1LD1LA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14826_06 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_0LA1RE_1LC0RG_0RC0LD_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_07 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RB_1LE0LA_1RF0LF_1RG0LG_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14826_08 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LC_1RE1LF_1RF1RG_0LF0LC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14826_09 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE1RG_1LF0LB_0LC0LF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE1LG_1RF0RB_0RC0RF_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_10 : ~halts (TM_from_str "1RB0RE_0RC0LA_0LD0LB_1RE0LE_0RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_11 : ~halts (TM_from_str "1RB0RE_0RC0LA_0LD0LD_1RE0LE_0RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14826_12 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_13 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0LF_0LE0RG_1RB1LC_0RA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0RF_0RE0LG_1LB1RC_0LA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14826_14 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD0LF_0LE0RG_1RB1LC_0RE---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD0RF_0RE0LG_1LB1RC_0LE---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
