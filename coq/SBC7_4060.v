(* SBC7_4060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LG_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1LB_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1RB_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1LC_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1RC_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC1RG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC1LG_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1RC_0LC0RA_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1LC_0RC0LA_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1RC_0LC0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1LC_0RC0LE_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LE_1RB1LG_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RE_1LB1RG_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4060_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RE_0LC---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LE_0RC---_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4060_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RE_0LC---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LE_0RC---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4060_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RE_0LC---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LE_0RC---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4060_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RE_0LC---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LE_0RC---_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
