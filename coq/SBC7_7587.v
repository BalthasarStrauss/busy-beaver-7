(* SBC7_7587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7587_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0LE0RB_0RE1LF_0LA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0RE0LB_0LE1RF_0RA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7587_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0LE0RB_0RE1LF_0LA---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0RE0LB_0LE1RF_0RA---_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7587_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0LE0RB_0RF1RF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0RE0LB_0LF1LF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7587_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0LE0RB_1RB1RF_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0RE0LB_1LB1LF_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7587_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0LE0RB_1RB1RF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0RE0LB_1LB1LF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7587_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0LE_0LA1LF_0LA---_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0RE_0RA1RF_0RA---_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7587_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0LE_0LA1LF_0LA---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0RE_0RA1RF_0RA---_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7587_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0LF_0LA1LF_0LA---_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0RF_0RA1RF_0RA---_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7587_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0LF_0RF1LF_0LA0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0RF_0LF1RF_0RA0RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7587_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_0LA1LF_0LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_0RA1RF_0RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7587_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_0LA1LF_0LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_0RA1RF_0RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7587_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_0LA1LF_0LA---_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_0RA1RF_0RA---_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7587_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_0RF1LF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_0LF1RF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7587_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_1LB1LF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_1RB1RF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7587_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_1LF0LD_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_1RF0RD_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
