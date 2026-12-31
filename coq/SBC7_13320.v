(* SBC7_13320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13320_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA0RC_1RF1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13320_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1RB_1RF1RB_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_13320_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD0RD_1LA1RE_0RF0LC_0RG1RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [1;0;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13320_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LC_1RA1RG_---1LF_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13320_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_0RC---_1LF1RG_1LA0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_0LC---_1RF1LG_1RA0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13320_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0RD_---1LB_1RE1RF_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13320_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1LA0LB_1RA0LB_1RB1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13320_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LG0LD_1LA---_1RF1RC_0RB0RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13320_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB0RF_0RG1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB0LF_0LG1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13320_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB0RF_0RG1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB0LF_0LG1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13320_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB0RF_1RF1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB0LF_1LF1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13320_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB1RF_1RG0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB1LF_1LG0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13320_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB1RF_1RG0LC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB1LF_1LG0RC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13320_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA0LG_1RB0RF_0LD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA0RG_1LB0LF_0RD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13320_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA1LG_0LG0RF_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA1RG_0RG0LF_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
