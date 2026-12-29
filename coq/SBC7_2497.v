(* SBC7_2497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE0RC_0LF1LG_1RD1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE0LC_0RF1RG_1LD1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE0RC_0LF1LG_1RE1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE0LC_0RF1RG_1LE1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2497_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE0RC_1LA1RF_---0RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE0LC_1RA1LF_---0LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE0RC_1LF1LG_1LG1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE0LC_1RF1RG_1RG1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2497_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE1RF_1LA0LG_0LF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE1LF_1RA0RG_0RF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2497_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE1RF_1LA0LG_0LF0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE1LF_1RA0RG_0RF0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2497_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE1RF_1LA0LG_0LF0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE1LF_1RA0RG_0RF0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2497_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LA_1LE1RF_1LA0LG_0LF0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RA_1RE1LF_1RA0RG_0RF0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE0RC_0LF1LG_1RD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE0LC_0RF1RG_1LD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE0RC_0LF1LG_1RD1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE0LC_0RF1RG_1LD1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE0RC_0LF1LG_1RE1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE0LC_0RF1RG_1LE1LD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2497_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE0RC_1LA1RF_---0RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE0LC_1RA1LF_---0LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2497_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE0RC_1LF1LG_1LG1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE0LC_1RF1RG_1RG1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2497_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2497_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1LC_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LB1RC_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
