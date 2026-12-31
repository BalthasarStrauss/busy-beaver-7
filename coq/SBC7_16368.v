(* SBC7_16368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16368_00 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RE1LD_1LB0RB_0RD---_0RC0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1LE1RD_1RB0LB_0LD---_0LC0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16368_01 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0RC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0LC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_02 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA1RD_0RE0LG_1LC1RB_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA1LD_0LE0RG_1RC1LB_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16368_03 : ~halts (TM_from_str "1RB1LF_0LC1RG_0RA1RD_0LD1LE_0LF0RB_1LB---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16368_04 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RD_1LE0RG_1LF0LA_1RG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LD_1RE0LG_1RF0RA_1LG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16368_05 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RE_1LE0RF_0LA1RD_0LG1LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LE_1RE0LF_0RA1LD_0RG1RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_06 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RF_1RE0LF_1LE0RA_0LG1LB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LF_1LE0RF_1RE0LA_0RG1RB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_07 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_08 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_09 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16368_10 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0RF_0LD1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0LF_0RD1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16368_11 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LE_1LF1LB_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16368_12 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LE_1LF1LB_0LA0RD_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16368_13 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LB_0RE0RG_1LE1RA_1LG0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RB_0LE0LG_1RE1LA_1RG0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16368_14 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LB_0RE0RG_1LE1RF_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RB_0LE0LG_1RE1LF_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
