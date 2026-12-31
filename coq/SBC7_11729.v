(* SBC7_11729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LB_0LB0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RB_0RB0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LB_0LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RB_0RB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LB_0LB1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RB_0RB1LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_0RG0LF_0LB1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_0LG0RF_0RB1LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_1RB0LB_1LG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_1LB0RB_1RG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_1RB0LB_1LG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_1LB0RB_1RG0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_1RB0LB_1LG0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_1LB0RB_1RG0LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_1RG0LF_0LB1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_1LG0RF_0RB1LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11729_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1RB0LF_1RG0LF_0LB1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1LB0RF_1LG0RF_0RB1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11729_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RE1LG_---0RF_0RA0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RC_1LE1RG_---0LF_0LA0RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
