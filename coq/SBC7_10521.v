(* SBC7_10521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10521_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_---1RG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_---1LG_1RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10521_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE0LF_0LB0LD_1LG0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE0RF_0RB0RD_1RG0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10521_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LF_0LB0LD_---0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RF_0RB0RD_---0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10521_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LF_0LB0LD_---0RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RF_0RB0RD_---0LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10521_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LF_0LB0LG_---0LE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RF_0RB0RG_---0RE_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10521_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LG_0LF0LD_1LA0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RG_0RF0RD_1RA0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10521_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LG_0LF0LD_1LC0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RG_0RF0RD_1RC0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10521_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE1LG_0LF0LD_1LC0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_1RE1RG_0RF0RD_1RC0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_10521_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RC1RF_1RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LC1LF_1LG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=00 d1=10 d1a=1 *)
Lemma sbc7_10521_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RE1RF_1RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LE1LF_1LG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C C (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0] [1;0] [1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10521_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_1LE1LG_0RB0LF_0LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_1RE1RG_0LB0RF_0RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10521_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_1LB1LF_---0RA_1LG0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE1RD_1RB1RF_---0LA_1RG0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10521_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_---0RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RB_0LD0RG_---0LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10521_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_---0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RB_0LD0RG_---0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10521_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LB_0RD0LG_---1RD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RB_0LD0RG_---1LD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
