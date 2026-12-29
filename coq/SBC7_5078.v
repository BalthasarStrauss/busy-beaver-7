(* SBC7_5078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_00 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RA_1RE1LG_0RF0LC_1LC1RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5078_01 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RA_1RE1LG_0RF0LC_1LC1RE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_02 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RB_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LB_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_03 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RB_1RE1LG_0RF0LC_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LB_1LE1RG_0LF0RC_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_04 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RB_1RE1LG_0RF0LC_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LB_1LE1RG_0LF0RC_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_05 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RC_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5078_06 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_07 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_08 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_09 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_10 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_11 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_12 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_13 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5078_14 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LE_0RF1RC_1LC1RG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
