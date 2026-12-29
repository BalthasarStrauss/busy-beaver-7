(* SBC7_4059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC0RA_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC0LA_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC0RA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC0LA_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC0LE_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4059_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC0RE_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC0LE_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4059_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC0RG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC0LG_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC1LB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC1RB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC1LB_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC1RB_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB0RE_0LC1LD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB0LE_0RC1RD_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0LB_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0RB_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0LB_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0RB_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4059_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LA_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RB_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LB_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RB_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LB_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4059_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA---_1RB1LG_0LC0RG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA---_1LB1RG_0RC0LG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
