(* SBC7_18683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC1LE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_01 : ~halts (TM_from_str "1RB0LF_0RC---_1RD---_0RE0LA_1LF0RF_0LG0LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD---_0LE0RA_1RF0LF_0RG0RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18683_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE0LB_1RF0RG_1LG0RD_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_18683_03 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RA_0LA0LE_0LG1LE_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RF_0RE0LA_1LF1LB_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LF_0LE0RA_1RF1RB_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18683_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_0LE0RA_1RB1LF_1LD0RG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_0RE0LA_1LB1RF_1RD0LG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18683_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_0LE0RA_1RB1LF_1LD1LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_0RE0LA_1LB1RF_1RD1RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18683_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1RE1LD_1LA1RC_1RC1LE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18683_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LD_1RE0LB_1RF0RG_1LG0RD_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_09 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_11 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LG_1LF0RF_0LC0LB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RG_1RF0LF_0RC0RB_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0RG_1LF0RF_0LC0LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0LG_1RF0LF_0RC0RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18683_14 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LG_0RE0LA_1LF0RF_0LC0LB_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RG_0LE0RA_1RF0LF_0RC0RB_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
