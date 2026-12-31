(* SBC7_15443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15443_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0LA0RF_0RG1RC_1RB0LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LE_0RA0LF_0LG1LC_1LB0RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15443_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0LE0RF_1LG0LF_0RD0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LE_0RE0LF_1RG0RF_0LD0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15443_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0LE0RF_1LG0LF_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LE_0RE0LF_1RG0RF_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15443_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RE_0RE0LF_0LG1LF_0LA0RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LE_0LE0RF_0RG1RF_0RA0LG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RF_0RE0RF_0LA1LE_0RC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LF_0LE0LF_0RA1RE_0LC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15443_05 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0RC_1LE0LF_1LF0LD_0LA0LG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1LD0LC_1RE0RF_1RF0RD_0RA0RG_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;1] [0] [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_06 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RE_0LA1LE_0RF0LA_1LG0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_07 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RE_0LA1LE_1RF0LA_1RA1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_08 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RE_1LC1LE_1RF0LA_1RA1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_09 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RF_1RE0LF_0LA0RB_0RE1LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_10 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RG_1LE1LG_1RA1LF_0RC0RF_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_11 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LG1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_12 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RE_1RE0LG_1LF1LB_0RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RA_0RD0LE_1LE0RG_1RF1RB_0LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15443_13 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15443_14 : ~halts (TM_from_str "1RB1LC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG1RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
