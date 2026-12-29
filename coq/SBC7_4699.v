(* SBC7_4699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RC1LF_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LC1RF_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4699_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_1RE1LF_0RA0LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_1LE1RF_0LA0RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB0RC_1LF1RA_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB0LC_1RF1LA_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4699_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB1LE_1LF1RA_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB1RE_1RF1LA_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB1LF_1LF1RA_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB1RF_1RF1LA_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LA1LF_1RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RA1RF_1LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LC1LF_1RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RC1RF_1LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LC1LF_1RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RC1RF_1LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LC1LF_1RA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RC1RF_1LA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF0LC_1RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF0RC_1LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF0LC_1RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF0RC_1LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_11 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF0LC_1RA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF0RC_1LA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF0RD_1RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF0LD_1LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF0RD_1RA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF0LD_1LA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4699_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB1LE_1LF1LF_1RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0LE0RD_1RB1RE_1RF1RF_1LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
