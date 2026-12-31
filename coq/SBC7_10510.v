(* SBC7_10510.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10510) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10510_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LA1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RA1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LC0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RC0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LC0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RC0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LC0RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RC0LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1LC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1RC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1RE0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1LE0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE1LG_0LF0LD_1RE1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE1RG_0RF0RD_1LE1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10510_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LA_0LF0LG_1LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RA_0RF0RG_1RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10510_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LA_1LF0LG_1RE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RA_1RF0RG_1LE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_0LG0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_0RG0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10510_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_0LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_0RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10510_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_0LG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_0RG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10510_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF0LD_1LE1LB_0RD0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF0RD_1RE1RB_0LD0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10510_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RF0LD_1LE1LB_0RD0LF_0LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LF0RD_1RE1RB_0LD0RF_0RG1RA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
