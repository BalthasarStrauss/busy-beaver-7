(* SBC7_13321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA1RG_1RB1LF_0LD---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA1LG_1LB1RF_0RD---_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=- *)
Lemma sbc7_13321_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RE1LD_0LE1LG_1RE1RF_0RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_13321_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA0LB_1RA0LB_1RG1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13321_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1LG_0RE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA---_1RB1RF_0LB1LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA---_1LB1LF_0RB1RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB0RF_1RG1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB0LF_1LG1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13321_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB1RF_1RG0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB1LF_1LG0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13321_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB1RF_1RG0LC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB1LF_1LG0RC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_0LG1RF_0LB1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_0RG1LF_0RB1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RB1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LB1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RB1LG_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LB1RG_0RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13321_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RB1LG_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LB1RG_0RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13321_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB1RF_1RG0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB1LF_1LG0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13321_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB1RF_1RG0LC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB1LF_1LG0RC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
