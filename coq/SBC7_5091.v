(* SBC7_5091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_5091_00 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_01 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_1RG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_02 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_03 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LG0LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RG0RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_5091_04 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1RG0LE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1LG0RE_0RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_05 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF1RF_1LB1LG_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF1LF_1RB1RG_0LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_06 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG0LF_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG0RF_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_07 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG0LF_0LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG0RF_0RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_08 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG0RF_0LE1LF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG0LF_0RE1RF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_09 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1LF_0RF0LE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1RF_0LF0RE_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_10 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1LF_0RF0LE_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1RF_0LF0RE_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_11 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1LF_0RG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1RF_0LG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_12 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1LF_1RE0RG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1RF_1LE0LG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_13 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1RF_---1LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1LF_---1RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5091_14 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LG1RF_0LG1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RG1LF_0RG1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
