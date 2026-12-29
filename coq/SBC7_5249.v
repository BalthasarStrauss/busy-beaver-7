(* SBC7_5249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_00 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB---_0RA0RC_0LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB---_0LA0LC_0RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_01 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB---_0RA0RG_0LC1RE_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB---_0LA0LG_0RC1LE_1LE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_02 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB---_0RA0RG_0LC1RE_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB---_0LA0LG_0RC1LE_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_03 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB---_0RA1LE_0LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB---_0LA1RE_0RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_04 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB0LG_0RA1RA_0LC1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB0RG_0LA1LA_0RC1LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_05 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB0LG_0RA1RA_0LC1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB0RG_0LA1LA_0RC1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB0RA_0RA1LG_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB0LA_0LA1RG_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LB_0RA1LG_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RB_0LA1RG_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5249_08 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LE_0RA1LG_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RE_0LA1RG_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LE_0RA1RG_0LC1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RE_0LA1LG_0RC1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LF_0RA---_0LG0RF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RF_0LA---_0RG0LF_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LF_0RA---_0LG1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RF_0LA---_0RG1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_12 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LF_0RA1RG_0LC1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RF_0LA1LG_0RC1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LG_0RA1LG_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RG_0LA1RG_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5249_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LB1LG_0RA1RA_0LC1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RB1RG_0LA1LA_0RC1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
