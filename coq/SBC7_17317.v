(* SBC7_17317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_17317_00 : ~halts (TM_from_str "1RB1RG_1LC1LC_---1LD_0LE0LA_1RF0LA_0RA0RF_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [1] [1;0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;1;1;0;1] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17317_01 : ~halts (TM_from_str "1RB1RG_1LC1LC_0LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17317_02 : ~halts (TM_from_str "1RB1RG_1LC1LC_0RA0LD_1LE0RC_1RF0LE_0LF1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17317_03 : ~halts (TM_from_str "1RB1RG_1LC1LC_0RA0LD_1LE0RC_1RF0LE_0RA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17317_04 : ~halts (TM_from_str "1RB1RG_1LC1LC_0RA0LD_1LE0RC_1RF0LE_0RA1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17317_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LA1RD_---0RE_0LF1RB_0RB0LC_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0RA1LD_---0LE_0RF1LB_0LB0RC_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17317_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RB0RD_1LF1LE_1LC---_1RG0LB_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_0LB0LD_1RF1RE_1RC---_1LG0RB_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17317_07 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_0RC1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17317_08 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_0RD1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17317_09 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_1LB0LC_1RC1LF_0RA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_1RB0RC_1LC1RF_0LA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17317_10 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_1RA1LC_1RA1RF_1RC0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17317_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LF1RD_0RA1LB_0LD0LF_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0RF1LD_0LA1RB_0RD0RF_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17317_12 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0LD1LB_0LC0LF_1RC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0RD1RB_0RC0RF_1LC---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110111 d1a=11 *)
Lemma sbc7_17317_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LF0LD_1RA---_0LB1LB_0RA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1RF0RD_1LA---_0RB1RB_0LA0LA_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [0;1;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17317_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0LD_1RE0LD_0RF0RE_0LB1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
