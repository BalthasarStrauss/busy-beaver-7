(* SBC7_14581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14581_00 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0RE_1LE1RF_0LF1RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14581_01 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14581_02 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RC_1LD1LE_0LA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14581_03 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RC_1LD1LE_0LA0LF_1LE1LG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE1RG_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14581_04 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RG_1LE1RF_0LF1RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14581_05 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0LC0RE_1RG0LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LF_1LA1RE_0RC0LE_1LG0RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14581_06 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0RF1RC_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14581_07 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0RF1RC_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14581_08 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0RF1RC_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14581_09 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RG_1RF1LE_1RF0LB_0LA0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LG_1LF1RE_1LF0RB_0RA0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14581_10 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14581_11 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RG_0LD1LE_1RA0LF_0LC0RE_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LG_0RD1RE_1LA0RF_0RC0LE_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14581_12 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RG_0LD1LE_1RA0LF_0LC0RE_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LG_0RD1RE_1LA0RF_0RC0LE_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14581_13 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RG_0LD1LE_1RA0LF_0LC0RE_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LG_0RD1RE_1LA0RF_0RC0LE_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14581_14 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RA_---0LE_1RE1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
