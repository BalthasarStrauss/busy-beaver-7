(* SBC7_17582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_17582_00 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RB_1LB0RE_1RD1LA_0LG0LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0LB_1RB0LE_1LD1RA_0RG0RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_17582_01 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0RB_1LB0RE_1RD1LG_0LG0LC_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0LB_1RB0LE_1LD1RG_0RG0RC_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17582_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RG_0LB0RF_1LC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LG_0RB0LF_1RC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17582_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RG_0LB1LA_0LC0RD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LG_0RB1RA_0RC0LD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17582_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_1LG1LF_0LC0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RA1RE_1RG1RF_0RC0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17582_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RB0LE_1LF1LB_0LA0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LB0RE_1RF1RB_0RA0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17582_06 : ~halts (TM_from_str "1RB0LA_0LB0LC_1RD0RC_0LE0RE_1RA1LF_1LG---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0RC_1LD0LC_0RE0LE_1LA1RF_1RG---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17582_07 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RD1LB_1RE---_1LA0RF_1LG0RB_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LD1RB_1LE---_1RA0LF_1RG0LB_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A D [0] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17582_08 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG1LD_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG1RD_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17582_09 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RG_1LE0LD_1RF1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LG_1RE0RD_1LF1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17582_10 : ~halts (TM_from_str "1RB0LA_0RC0LD_1RD0RC_1LE0LG_1LF0LE_1RA1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1LD0LC_1RE0RG_1RF0RE_1LA1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17582_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD---_1LE1LG_0LG0LF_1LD0LE_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD---_1RE1RG_0RG0RF_1RD0RE_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17582_12 : ~halts (TM_from_str "1RB0LA_0RC1LD_1RD1RE_1LE0LF_0RA0LB_1RB0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1LD1LE_1RE0RF_0LA0RB_1LB0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17582_13 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RA_1LE1RA_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD0LA_1RE1LA_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17582_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE0LG_0LF1LE_1RB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE0RG_0RF1RE_1LB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
