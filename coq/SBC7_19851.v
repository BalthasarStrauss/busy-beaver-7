(* SBC7_19851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19851_00 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0LE0LB_0LA1RE_1LG0LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0RE0RB_0RA1LE_1RG0RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19851_01 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RE_0LE0LB_0LA1RE_1LG0LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LE_0RE0RB_0RA1LE_1RG0RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19851_02 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RD_0LD1RE_0LA0LG_1LE1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LD_0RD1LE_0RA0RG_1RE1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19851_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RE_0LC0RA_0LF1RE_1LG1RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LE_0RC0LA_0RF1LE_1RG1LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19851_04 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RE_0LE1RA_1RF0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19851_05 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RF_0LE0RA_0RG0LF_1RE1LD_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19851_06 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RF_0LE0RA_1RB0LF_1RG1LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19851_07 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RG_1RE1LF_1RC0RE_1RA0LC_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19851_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LB_1LE0RE_0LA0LE_0LG0LC_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RB_1RE0LE_0RA0RE_0RG0RC_0LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19851_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LB_1LE0RE_0LA0LE_1LG0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RB_1RE0LE_0RA0RE_1RG0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_19851_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LG_1LE0RA_0LA0LE_1RC0LC_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19851_11 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RA_0LA0LA_0LE0LG_1RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19851_12 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RA_0LA0LF_0RG0LE_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19851_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RA_0LA0LF_0RG0LE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19851_14 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1RE1RA_0LA0LF_0RG0LE_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
