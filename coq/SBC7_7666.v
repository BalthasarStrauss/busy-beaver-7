(* SBC7_7666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RE_0RA0LG_0RB0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LE_0LA0RG_0LB0RF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LA0RC_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RA0LC_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LA0RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RA0LF_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LA0RF_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RA0LF_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LD0LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RD0RG_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LD0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RD0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LG0RC_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RG0LC_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0LG0RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0RG0LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA---_0RC0RB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA---_0LC0LB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA0LE_0LD0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA0RE_0RD0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA1LB_0LD0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA1RB_0RD0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RA1RB_0LD0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LA1LB_0RD0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA0RG_0RF---_1RB0RC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA0LG_0LF---_1LB0LC_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA1RC_0RA0LF_0LA0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA1LC_0LA0RF_0RA0LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7666_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0LE_0LA1RC_0RA0LG_---0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0RE_0RA1LC_0LA0RG_---0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
