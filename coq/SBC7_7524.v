(* SBC7_7524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_00 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0LF_1RF0RA_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0RF_1LF0LA_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_01 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0LF_1RG0RA_0RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0RF_1LG0LA_0LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0LF_1RG0RA_0RE0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0RF_1LG0LA_0LE0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_03 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_0RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_0LG---_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_04 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LF0RA_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RF0LA_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_05 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_0LG0RF_1RB---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_0RG0LF_1LB---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7524_06 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7524_07 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7524_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_09 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_10 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0RG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0LG---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_11 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_0RG---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_0LG---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_12 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LF0RA_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RF0LA_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_13 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RB_1LG0RF_1RB0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LB_1RG0LF_1LB0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7524_14 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1LA_0LA0RF_---0RA_---0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1RA_0RA0LF_---0LA_---0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
