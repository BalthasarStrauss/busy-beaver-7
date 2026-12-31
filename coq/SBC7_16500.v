(* SBC7_16500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16500_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF0RE_0LA0LA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16500_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF0RE_1RE0LA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16500_02 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF1LE_1RE0LA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16500_03 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF1RE_0LA0LA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16500_04 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1LE1RA_0LF1RE_0LA0RE_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16500_05 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RB_1RE1RA_1LE1RF_0LA0LA_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16500_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RE_1LE1RC_0LF0RB_0LA1RB_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_16500_07 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_0RE1LB_1LE0LF_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_0LE1RB_1RE0RF_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16500_08 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RB_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16500_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RG_1LE0LB_1LF0LA_0LE1RE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LG_1RE0RB_1RF0RA_0RE1LE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16500_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RG_1LE0LB_1LF0LA_0LE1RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LG_1RE0RB_1RF0RA_0RE1LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16500_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RG_1LE1RF_0LF0LE_0LA0RC_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LG_1RE1LF_0RF0RE_0RA0LC_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_16500_12 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LD_0RE0RF_1LE0LF_0LA0LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RD_0LE0LF_1RE0RF_0RA0RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_16500_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE0RF_1LE0LF_0LA0LF_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE0LF_1RE0RF_0RA0RF_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16500_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_0RE1RB_1LB0LF_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_0LE1LB_1RB0RF_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
