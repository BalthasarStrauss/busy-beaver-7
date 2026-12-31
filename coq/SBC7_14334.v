(* SBC7_14334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_00 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_01 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_02 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_03 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_04 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_05 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14334_07 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RD_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=111100 d1a=11 *)
Lemma sbc7_14334_08 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RG_0LE0RA_1LF0RE_0LA0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LG_0RE0LA_1RF0LE_0RA0RF_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14334_09 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1LE_1RE0RF_0RF1LB_1LG0RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1RE_1LE0LF_0LF1RB_1RG0LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14334_10 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RE_0RE1LD_1LF0LF_0LG0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LE_0LE1RD_1RF0RF_0RG0LA_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14334_11 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1RC0LE_1LD1RE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14334_12 : ~halts (TM_from_str "1RB0LG_0RC---_0RD---_0RE0RF_1LE0LF_0LA0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD---_0LE0LF_1RE0RF_0RA0RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14334_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LA_1LE0RA_1RF0LA_0LE1LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RA_1RE0LA_1LF0RA_0RE1RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14334_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LC_1RE1LF_0RF0LA_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RC_1LE1RF_0LF0RA_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
