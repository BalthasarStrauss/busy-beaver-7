(* SBC7_12402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12402_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1LF1RG_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1RF1LG_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1RD0LF_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1LD0RF_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12402_02 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_0LE0LB_1RD1LF_0RA---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_0RE0RB_1LD1RF_0LA---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF0RA_0RE---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF0LA_0LE---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF0RA_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF0LA_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF0RA_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF0LA_0LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF0RA_0RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF0LA_0LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF1LF_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF1RF_0LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12402_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0RB_1LE0LB_1LF1LF_0RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0LB_1RE0RB_1RF1RF_0LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0LE_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0RE_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_10 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0LF_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0RF_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_11 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0RD_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0LD_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0RE_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0LE_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0RF_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0LF_1LG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12402_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD1LC_0LE0LB_0LF0RF_1RG---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD1RC_0RE0RB_0RF0LF_1LG---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
