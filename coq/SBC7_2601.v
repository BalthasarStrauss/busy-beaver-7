(* SBC7_2601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2601_00 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RD_0LE1RB_0RG1LF_1LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LD_0RE1LB_0LG1RF_1RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_01 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RD_0LE1RB_1RB1LC_---1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LD_0RE1LB_1LB1RC_---1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_02 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RD_0LE1RB_1RF1LC_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_03 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RD_0LE1RB_1RF1LC_0RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_04 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RD_1LE1RB_1RA0RB_1LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LD_1RE1LB_1LA0LB_1RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2601_05 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RE_1LE---_0LG1RF_0RB0LA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LE_1RE---_0RG1LF_0LB0RA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2601_06 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE0RF_1LG1LF_0LA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE0LF_1RG1RF_0RA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_07 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1LB_1LG1LF_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1RB_1RG1RF_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_08 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1LB_1LG1LF_0LA1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1RB_1RG1RF_0RA1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_09 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1LB_1LG1LF_0LA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1RB_1RG1RF_0RA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2601_10 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1RB_1LG1LF_0LA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1LB_1RG1RF_0RA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2601_11 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1RG_0RF1LC_1LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1LG_0LF1RC_1RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2601_12 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1RG_1RB1LC_1LA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1LG_1LB1RC_1RA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2601_13 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1RG_1RB1LC_1LE0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1LG_1LB1RC_1RE0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2601_14 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1RG_1RB1LC_1LE1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1LG_1LB1RC_1RE1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
