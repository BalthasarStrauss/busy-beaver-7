(* SBC7_17937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17937_00 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RB_1RC1LE_1LG1LF_0LA0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LB_1LC1RE_1RG1RF_0RA0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17937_01 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RB_1RC1LE_1LG1LF_1LA0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LB_1LC1RE_1RG1RF_1RA0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17937_02 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RF_0LB0RE_1LB0LC_1LG0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0LF_0RB0LE_1RB0RC_1RG0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17937_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RG_0LB1LA_0LC0RG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LG_0RB1RA_0RC0LG_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17937_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17937_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LE_0LG1LC_0RF0RE_1LG0LA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RE_0RG1RC_0LF0LE_1RG0RA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B C [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17937_06 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RC_1RE0RA_1LB0LF_0RC1LG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [0;1;0;1] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17937_07 : ~halts (TM_from_str "1RB0LA_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17937_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1LD_1LB1LG_0RF1RB_1LG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA1RD_1RB1RG_0LF1LB_1RG1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17937_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD0LC_1RB1LB_1RF1RG_0RA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD0RC_1LB1RB_1LF1LG_0LA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17937_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LD0LC_1RE1LB_---0RF_1RG1RE_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RD0RC_1LE1RB_---0LF_1LG1LE_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17937_11 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LE_0RE0LD_1LF0RG_0LC0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RE_0LE0RD_1RF0LG_0RC0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17937_12 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0RC_1LE0LG_0LB0LF_1LD---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LA_1LD0LC_1RE0RG_0RB0RF_1RD---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17937_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RA_1LE0RG_1LF0LD_1RD0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LA_1RE0LG_1RF0RD_1LD0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_17937_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RA_1LE1LA_1LF0LD_0RD0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LA_1RE1RA_1RF0RD_0LD0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
