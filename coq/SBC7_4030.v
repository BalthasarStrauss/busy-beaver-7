(* SBC7_4030.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4030) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4030_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RB_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LB_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4030_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RB_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LB_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4030_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LB_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LB_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RC_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LC_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RC_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LC_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RE_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LE_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4030_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4030_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LB_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RB_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
