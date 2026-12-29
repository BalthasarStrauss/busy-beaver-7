(* SBC7_1715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_00 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF0RB_1LC0RC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF0LB_1RC0LC_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_01 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF0RB_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF0LB_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_02 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF0RB_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF0LB_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_03 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF1RB_1LC0RC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF1LB_1RC0LC_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_04 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF1RB_1LC0RC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF1LB_1RC0LC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_05 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF1RB_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF1LB_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_06 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LE_1RE1LG_0RF1RB_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1RE_1LE1RG_0LF1LB_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_07 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LF_1LE1RD_1RA0RG_1RD0LG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1715_08 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LF_1RE0RG_1RA0RD_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_09 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LG_0RE1RF_1LF1RE_1RA0RD_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1715_10 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LG_1RE1LD_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1715_11 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1LG_1RE1LD_0RF1RF_1RA0RE_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_12 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1RE_1RE1LE_1LF1LB_1RF0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1LE_1LE1RE_1RF1RB_1LF0LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_13 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1RE_1RE1LG_0RF0RB_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1LE_1LE1RG_0LF0LB_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1715_14 : ~halts (TM_from_str "1RB0LC_0LA---_0LD1RE_1RE1LG_0RF0RB_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD1LE_1LE1RG_0LF0LB_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
