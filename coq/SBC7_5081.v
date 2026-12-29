(* SBC7_5081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_00 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_01 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_02 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LB_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RB_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_03 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LB_1RC1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RB_1LC1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_04 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LB_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RB_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_05 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LB_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RB_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_06 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LB_1RC1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RB_1LC1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_07 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LC_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RC_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_08 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1LC_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1RC_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_09 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1RC_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_10 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1RC_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_11 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE0RE_0LF1RC_1RD1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5081_12 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1LF_0LF0RF_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_13 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1RC_0LF0RF_1RC1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5081_14 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LE_1LE1RC_0LF0RF_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
