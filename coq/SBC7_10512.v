(* SBC7_10512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_---1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_---1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0LB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0RB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_0RB1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_0LB1RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1LA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1RA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1RB0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1LB0LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10512_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1RB1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1LB1RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LB0LD_1RE0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RB0RD_1LE0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10512_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF1LD_1LE1LG_0LF0LD_1LC0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF1RD_1RE1RG_0RF0RD_1RC0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10512_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_0LF0LG_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_0RF0RG_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10512_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_1LA0LF_0LC0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_1RA0RF_0RC0RA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10512_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_1LA0LF_0LC1LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_1RA0RF_0RC1RA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10512_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_1LA0LF_0LC1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_1RA0RF_0RC1RC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10512_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_1LF0LG_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_1RF0RG_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10512_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG0LD_1LE1LB_1LF0LG_1RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG0RD_1RE1RB_1RF0RG_1LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
