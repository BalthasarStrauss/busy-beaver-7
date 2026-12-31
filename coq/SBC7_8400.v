(* SBC7_8400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8400_00 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE0LG_1LF0LE_0LA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE0RG_1RF0RE_0RA0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_01 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_02 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_03 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LG_0LA0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RG_0RA0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_04 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LG_0LA0RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RG_0RA0LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_05 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF0LG_1RE0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF0RG_1LE0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_06 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8400_07 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_1LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_1RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8400_08 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_1LF0LE_0LA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_1RF0RE_0RA0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8400_09 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RD_1LE1RB_1LF0LG_0LA0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LD_1RE1LB_1RF0RG_0RA0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_10 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RG_1LE1RB_0LF0LE_0LA0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LG_1RE1LB_0RF0RE_0RA0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8400_11 : ~halts (TM_from_str "1RB1LD_1RC1LC_0RD0RG_1LE1RB_0LF0LE_1RE0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_0LD0LG_1RE1LB_0RF0RE_1LE0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8400_12 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LD0RD_0LA0LE_0RA1LF_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_1RD0LD_0RA0RE_0LA1RF_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8400_13 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LD0RD_0LA0LE_0RA1LF_1LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RC_1RD0LD_0RA0RE_0LA1RF_1RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8400_14 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
