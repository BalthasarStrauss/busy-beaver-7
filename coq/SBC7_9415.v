(* SBC7_9415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9415_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RG_0LA0LD_1LF---_1LC1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LG_0RA0RD_1RF---_1RC1LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9415_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LF_0LA---_0LF0RC_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RF_0RA---_0RF0LC_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9415_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LF_0LA---_0LF0RG_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RF_0RA---_0RF0LG_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LG_0LA---_0LF0LG_0RC0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RG_0RA---_0RF0RG_0LC0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9415_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LG_0LA---_0LF0RG_0RC0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RG_0RA---_0RF0LG_0LC0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9415_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1LG_1LA0RF_1LC1RE_---1RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1RG_1RA0LF_1RC1LE_---1LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0LG0LD_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0RG0RD_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9415_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_0LG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9415_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0LA---_0LF0LG_0RC0LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0RA---_0RF0RG_0LC0RD_1LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
