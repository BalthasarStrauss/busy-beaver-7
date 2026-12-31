(* SBC7_19653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19653_00 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RG_0RE1LG_1LF0LB_0RD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD0LG_0LE1RG_1RF0RB_0LD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19653_01 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1LF_0LA0LC_0RF0RA_1LC1RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1RF_0RA0RC_0LF0LA_1RC1LG_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19653_02 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RC_0RE1LE_1LF1RF_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LC_0LE1RE_1RF1LF_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19653_03 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RC_0RE1RF_1LF1RF_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LC_0LE1LF_1RF1LF_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19653_04 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RC_0RE1RG_1LF1RF_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LC_0LE1LG_1RF1LF_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_05 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_19653_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LF_1LE0RG_1LF0LB_0LG1RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RF_1RE0LG_1RF0RB_0RG1LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19653_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LA_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19653_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LE_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RA_1LE0RE_0LF0LG_1RC1LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LA_1RE0LE_0RF0RG_1LC1RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19653_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1RE0RF_0LF0LB_0LA1LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LG_1LE0LF_0RF0RB_0RA1RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RB1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_0RF0LA_0LA0LB_0RA0RG_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RC_0LE1RA_0RG1LF_0LA---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LC_0RE1LA_0LG1RF_0RA---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19653_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0LB_0LF0RC_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0RB_0RF0LC_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
