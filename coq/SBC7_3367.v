(* SBC7_3367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3367_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LC1RD_0RG0LA_0RF1RC_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3367_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LC1RD_1LA0RC_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RC1LD_1RA0LC_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA---_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA---_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RA_1LF1RG_1LA0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LA_1RF1LG_1RA0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RA_1LF1RG_1LA0LF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LA_1RF1LG_1RA0RF_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RA_1LF1RG_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LA_1RF1LG_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RE_1LF0RG_1LA0LF_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LE_1RF0LG_1RA0RF_1LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RG_1LF1RG_1LA0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LG_1RF1LG_1RA0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RG_1LF1RG_1LA0LF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LG_1RF1LG_1RA0RF_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RA0RG_1LF1RG_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LA0LG_1RF1LG_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3367_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0RD0LE_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0LD0RE_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_3367_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_1LA0LF_1LC1RF_0LG1LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_1RA0RF_1RC1LF_0RG1RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3367_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_1RA0RF_0LF1LA_1LG1RD_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=1101 *)
Lemma sbc7_3367_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0LC_1LA0LG_1RF1RE_1RA0RC_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=01 *)
Lemma sbc7_3367_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RD_0LA---_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LD_0RA---_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.
