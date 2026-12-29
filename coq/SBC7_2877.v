(* SBC7_2877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LC_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RC_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LC_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LC_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LF_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LA---_0LG0RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RA---_0RG0LF_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2877_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2877_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
