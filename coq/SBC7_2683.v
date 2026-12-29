(* SBC7_2683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2683_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2683_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_0LG0RA_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_0RG0LA_0LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_2683_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_2683_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_2683_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG0RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG0LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_2683_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2683_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2683_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LC0RA_1LE---_1LF0LA_1LG1LB_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RC0LA_1RE---_1RF0RA_1RG1RB_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE0RC_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE0LC_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE0RG_1LA1LF_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE0LG_1RA1RF_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE0RG_1LA1LF_0LA---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE0LG_1RA1RF_0RA---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE0RG_1LA1LF_0LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE0LG_1RA1RF_0RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2683_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE1RG_1LB1LC_0LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE1LG_1RB1RC_0RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE1RG_1LB1LC_0LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE1LG_1RB1RC_0RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2683_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD1RB_0LE0RG_1LA1LF_0LA---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
