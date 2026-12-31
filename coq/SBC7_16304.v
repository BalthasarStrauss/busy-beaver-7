(* SBC7_16304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16304_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1RB0LA_0LF1LG_1LD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16304_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_---0LA_0LB0RF_0LG1RB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LF_---0RA_0RB0LF_0RG1LB_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16304_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_---0LA_0LB0RF_1LG1RB_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LF_---0RA_0RB0LF_1RG1LB_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16304_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_---0LA_0LB1RC_0LG1RB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LF_---0RA_0RB1LC_0RG1LB_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16304_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RF_---0LA_0LB1RC_1LG1RB_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LF_---0RA_0RB1LC_1RG1LB_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16304_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LE_---0LA_0LB0RF_0LC1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RE_---0RA_0RB0LF_0RC1LG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16304_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LE_---0LA_0LB1RB_0LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RE_---0RA_0RB1LB_0RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LE_0RE0LA_0LB0RF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RE_0LE0RA_0RB0LF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB1LG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB1RG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB1LG_0LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB1RG_0RA0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB1LG_0LA0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB1RG_0RA0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB1LG_0LA0RF_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB1RG_0RA0LF_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16304_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LF0LC_0RB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16304_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_0LA0LA_0LB0LG_0LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_0RA0RA_0RB0RG_0RA0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
