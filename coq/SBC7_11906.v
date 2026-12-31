(* SBC7_11906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD0LG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1LF0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1RF0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1LF0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1RF0LG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1LF1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1RF1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_06 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1RB0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1LB0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1RB0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1LB0LG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1RB0RG_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1LB0LG_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_1RB1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_1LB1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_10 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LE_0RA---_1LF0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RE_0LA---_1RF0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LE_0RA---_1LF0RG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RE_0LA---_1RF0LG_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_12 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LE_0RA0RG_1LE1RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RE_0LA0LG_1RE1LD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_13 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1LE_0RA0RG_1LF1RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1RE_0LA0LG_1RF1LD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11906_14 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB1RF_0RA---_1LF0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB1LF_0LA---_1RF0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
