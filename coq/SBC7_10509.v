(* SBC7_10509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LE1LF_0LB0LD_0LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_1RE1RF_0RB0RD_0RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LE1LF_0LB0LD_1LG0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_1RE1RF_0RB0RD_1RG0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0RD_1LE1LD_1LF1LG_0LB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0LD_1RE1RD_1RF1RG_0RB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_0LE1LE_1LB0LF_0LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_0RE1RE_1RB0RF_0RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_0RA1LE_---0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_0LA1RE_---0RF_0RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_1LG0LF_---0LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RB1RE_1RG0RF_---0RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE0LF_0LB0LD_---1RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE0RF_0RB0RD_---1LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE0LF_0LB0LD_1LG0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE0RF_0RB0RD_1RG0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LF_0LB0LD_---0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RF_0RB0RD_---0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LF_0LB0LD_---0RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RF_0RB0RD_---0LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LF_0LB0LG_---0LE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RF_0RB0RG_---0RE_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10509_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC0RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC0LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10509_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_0LC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_0RC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
