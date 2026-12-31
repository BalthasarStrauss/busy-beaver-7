(* SBC7_11778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_11778_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RG0LD_1RE---_1LB0RG_0LB1LD_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_0LG0RD_1LE---_1RB0LG_0RB1RD_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11778_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11778_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0LG0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0RG0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11778_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0LG1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0RG1RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0RA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0LA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0RC0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0LC0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0RC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0LC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0RC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0LC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_11 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_11778_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11778_13 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11778_14 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG1RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
