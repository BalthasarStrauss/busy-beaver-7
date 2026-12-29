(* SBC7_1131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1131_00 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD1LB_1LA0RE_1RC1RC_1LD0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD1RB_1RA0LE_1LC1LC_1RD0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1131_01 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD1LB_1LA0RE_1RC1RC_1LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1LD1RB_1RA0LE_1LC1LC_1RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1131_02 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RA0RD_0RE1RD_1LF1LB_1LE---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RG_1LA0LD_0LE1LD_1RF1RB_1RE---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0LA0RE_1RF0LC_0RD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_04 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0LA0RE_1RF0LG_0RD0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_05 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_06 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_1131_07 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1131_08 : ~halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1131_09 : ~halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1131_10 : ~halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1131_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE1RG_1RF0LF_1LD0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_---0RD_1RE1LG_1LF0RF_1RD0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_12 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_13 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0LG_1RE0LF_0LC1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0RG_1LE0RF_0RC1LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1131_14 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RA_1LF0LG_1LG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LA_1RF0RG_1RG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
