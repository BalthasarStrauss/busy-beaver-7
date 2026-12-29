(* SBC7_5588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_00 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_01 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_02 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RE_1RB0LF_0RA0LG_1LC1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LE_1LB0RF_0LA0RG_1RC1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_04 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_0RE0LG_---1LA_0RA0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_0LE0RG_---1RA_0LA0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_05 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_0RE0LG_---1LA_0RA0LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_0LE0RG_---1RA_0LA0RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5588_06 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_0RE0LG_---1LA_0RA0LB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_0LE0RG_---1RA_0LA0RB_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_07 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_08 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_09 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RB_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_10 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_11 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LE_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RE_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_12 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LE_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RE_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_13 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0RA_0RA0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0LA_0LA0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5588_14 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0RA_0RA0LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0LA_0LA0RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
