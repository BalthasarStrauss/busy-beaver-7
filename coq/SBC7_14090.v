(* SBC7_14090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1LC_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1RC_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE1LA_0LB0RE_0LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE1RA_0RB0LE_0RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB0RE_0LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB0LE_0RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RG_1LE0RE_0LB1LC_0LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LG_1RE0LE_0RB1RC_0RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RD0LA_1RC0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_14090_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_0RF0LA_1LD1RC_---0LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14090_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RB0LA_1LD1RG_---1RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14090_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RB_0LG0LE_1LF1LB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LB_0RG0RE_1RF1RB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14090_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RF_0LD1LA_0LC0RA_1LE1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LF_0RD1RA_0RC0LA_1RE1LG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14090_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LA_0LC0RG_1LD0RF_0RA1RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14090_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LA_0LC0RG_1LD0RF_0RA1RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14090_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1LA_0LC1RG_1LD0RF_0RA1RF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14090_12 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RC_1RF1LE_1LF0LD_1RA1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_0RD0LC_1LF1RE_1RF0RD_1LA1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14090_13 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RF_1LB0RE_0RC0LD_1RD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14090_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RF_1LB0RE_0RC0LE_1RD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
