(* SBC7_2617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_00 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RF_1LA0LE_0LC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LF_1RA0RE_0RC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RF_1LA0LE_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LF_1RA0RE_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RF_1LA0LE_0LF1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LF_1RA0RE_0RF1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RG_1LA0LF_1LA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LG_1RA0RF_1RA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_04 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RG_1LA0LF_1LA---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LG_1RA0RF_1RA---_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_05 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RA_1LE1RG_1LA0LF_1LA---_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LA_1RE1LG_1RA0RF_1RA---_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_08 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_0LC1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_0RC1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_09 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_1LC0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_1RC0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_10 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_1LC1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_1RC1LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_11 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LE1RF_1LA0LE_1LC1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RE1LF_1RA0RE_1RC1LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_2617_12 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD1LE_1LE1RG_1LA1LF_0LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD1RE_1RE1LG_1RA1RF_0RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_13 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD1LF_1LE1RG_0RC0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD1RF_1RE1LG_0LC0RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_2617_14 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD1RB_1LE1RF_1LA0LE_0LF0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD1LB_1RE1LF_1RA0RE_0RF0LG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
