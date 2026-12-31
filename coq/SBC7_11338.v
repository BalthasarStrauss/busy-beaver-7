(* SBC7_11338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RB---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LB---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RB---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LB---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RE---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LE---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RE---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LE---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_0LG---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_1RC---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_1LC---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_0LE0LG_1LF1RA_1RC---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_0RE0RG_1RF1LA_1LC---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LB1LF_0RG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RB1RF_0LG---_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RA_0RG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LA_0LG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RA_0RG---_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LA_0LG---_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RA_1RG---_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LA_1LG---_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RD_0RG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LD_0LG---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RD_0RG---_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LD_0LG---_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11338_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD1LB_1RB0LE_0LF0RD_1RG---_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD1RB_1LB0RE_0RF0LD_1LG---_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
