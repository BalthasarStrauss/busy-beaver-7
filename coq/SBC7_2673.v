(* SBC7_2673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2673_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE0RD_0RG1LF_1RE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE0LD_0LG1RF_1LE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE0RD_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE0LD_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_0LB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2673_05 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_1LA0LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_1RA0RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2673_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_1LA1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_1RA1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2673_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RF_1RB1LC_0RC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LF_1LB1RC_0LC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2673_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE0RF_1LA1LF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE0LF_1RA1RF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1LB_1LA1LF_0LA0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1RB_1RA1RF_0RA0LF_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2673_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1LB_1LA1LF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1RB_1RA1RF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2673_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1RB_1LA1LF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1LB_1RA1RF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2673_13 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE0RA_0LA1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE0LA_0RA1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2673_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE0RA_0RB1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE0LA_0LB1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
