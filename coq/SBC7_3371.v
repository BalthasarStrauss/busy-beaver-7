(* SBC7_3371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3371_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_0LA1RG_1LF0RA_1LA0LD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_0RA1LG_1RF0LA_1RA0RD_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA1LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LG0RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RG0LF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LG1RB_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RG1LB_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LG1RB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RG1LB_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LG1RB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RG1LB_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LG1RB_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RG1LB_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_1RG1RB_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_1LG1LB_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RG_0LA0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LG_0RA0LF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RG_0LA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LG_0RA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RG_0LG0RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LG_0RG0LF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RG_0LG1RB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LG_0RG1LB_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3371_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD1LG_0LA0RF_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD1RG_0RA0LF_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
