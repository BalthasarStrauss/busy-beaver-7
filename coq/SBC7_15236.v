(* SBC7_15236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_15236_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1LA_1LB1LA_0LF0LB_0LA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD1RA_1RB1RA_0RF0RB_0RA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15236_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1RF_1LB0RA_1LE0LF_0LD1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD1LF_1RB0LA_1RE0RF_0RD1RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15236_03 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15236_05 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE1LA_0LB---_0LC0RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE1RA_0RB---_0RC0LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_06 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_07 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LG_1LE0RE_0LB0RE_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RG_1RE0LE_0RB0LE_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_08 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD0LG_1LE0RE_0LB1LA_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD0RG_1RE0LE_0RB1RA_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15236_09 : ~halts (TM_from_str "1RB0RG_1RC1LF_0RD1LF_1LE1RC_0LB---_0LG0LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_0LD1RF_1RE1LC_0RB---_0RG0RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15236_10 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1LE0LD_1RE0RB_0LD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15236_11 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_1RE0LD_0LF0RB_1LD0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15236_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RD_0RB0LE_1RA1LD_0RA0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15236_13 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_---0LC_0LB1LF_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LE_---0RC_0RB1RF_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15236_14 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_---0LC_0LE1LF_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LE_---0RC_0RE1RF_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
