(* SBC7_3368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3368_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RD_0LA0RG_1LF0RA_1LA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LD_0RA0LG_1RF0LA_1RA0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3368_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RD_0LA0RG_1LF0RA_1LA0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LD_0RA0LG_1RF0LA_1RA0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3368_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RD_0LA1LG_1LF0RA_1LA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LD_0RA1RG_1RF0LA_1RA0RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RA_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LA_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RA_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LA_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RA_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LA_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RF_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LF_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RF_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LF_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC0RF_1RB1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC0LF_1LB1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3368_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_0LA0LG_1LC1LB_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_0RA0RG_1RC1RB_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3368_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RG_0LA---_1LF0RA_1LA0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LG_0RA---_1RF0LA_1RA0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_3368_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RG_0LA0RD_0RF1LG_1LC---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_3368_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RC_0RA1RA_1LF0RA_0LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LC_0LA1LA_1RF0LA_0RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_3368_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RD_0LA0RA_1LF0RG_1LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LD_0RA0LA_1RF0LG_1RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_3368_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RD_0LA0RG_1LF0RA_1LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LD_0RA0LG_1RF0LA_1RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
