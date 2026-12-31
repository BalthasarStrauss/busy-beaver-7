(* SBC7_12401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LD_1LE1LG_1LF0LB_1RE---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RD_1RE1RG_1RF0RB_1LE---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0LE_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0RE_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0LF_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0RF_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0RD_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0LD_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0RE_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0LE_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0RF_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0LF_1LG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF0RF_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF0LF_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF1RG_1RD---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF1LG_1LD---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_0LF1RG_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_0RF1LG_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF0LE_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF0RE_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF0RD_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF0LD_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF0RE_0RA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF0LE_0LA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF0RE_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF0LE_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF1LF_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF1RF_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12401_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF1RG_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF1LG_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
