(* SBC7_19930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19930_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RF_1LE0LD_0LA0LA_0RE0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LF_1RE0RD_0RA0RA_0LE0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19930_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RF_1LE0LD_0LA0LA_0RE0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LF_1RE0RD_0RA0RA_0LE0LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19930_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RF_1LE0LD_0LA0LA_0RE0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LF_1RE0RD_0RA0RA_0LE0LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19930_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_1RE1LA_0LD---_0RB0LD_0LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19930_04 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE1RE_0LB0RE_1LG0LE_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE1LE_0RB0LE_1RG0RE_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19930_05 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1LE1RE_0LB0RE_1LG0LE_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1RE1LE_0RB0LE_1RG0RE_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19930_06 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0LE_0LB0RE_1LG1LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0RE_0RB0LE_1RG1RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19930_07 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0LE_0LB0RE_1LG1LE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0RE_0RB0LE_1RG1RE_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19930_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0LG_0LB0RE_1LD1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0RG_0RB0LE_1RD1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19930_09 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LE_1RE1LG_0LB0RE_1LD1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RE_1LE1RG_0RB0LE_1RD1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19930_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LE_1RE0LE_0LB0RG_1LD1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RE_1LE0RE_0RB0LG_1RD1RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19930_11 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RG_0LE0LD_0LA---_0RB0LA_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19930_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_---0LE_1LF1LA_1LB0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_---0RE_1RF1RA_1RB0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19930_13 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_0LG1LE_1LF0LA_0LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_0RG1RE_1RF0RA_0RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19930_14 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_0LG1LE_1LF0LA_0LC0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_0RG1RE_1RF0RA_0RC0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
