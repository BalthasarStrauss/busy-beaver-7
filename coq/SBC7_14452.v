(* SBC7_14452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG1RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG1LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0LF_0LB1RA_0RB---_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0RF_0RB1LA_0LB---_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LB1LF_1RA---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RB1RF_1LA---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LB1RF_0LD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RB1LF_0RD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB0LA_0LB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB0RA_0RB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB1LA_0LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB1RA_0RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB1RC_0LB1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB1LC_0RB1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LE_1LE0RE_0LB1RF_0LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RE_1RE0LE_0RB1LF_0RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LF_1LE0RE_0LB1RC_0LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RF_1RE0LE_0RB1LC_0RA1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LG_1LE0LF_0LB0RA_0RB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RG_1RE0RF_0RB0LA_0LB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_14452_10 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0RC_0RE0LF_1LA1RA_0LB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_11 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0RE_1LE0RE_0LB1RF_0LC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0LE_1RE0LE_0RB1LF_0RC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_12 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0RG_1LE0RE_0LB1RF_0LC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0LG_1RE0LE_0RB1LF_0RC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14452_13 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0LF_0LB1RA_0RB---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0RF_0RB1LA_0LB---_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14452_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0LB0LC_0LB1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0RB0RC_0RB1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
