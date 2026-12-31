(* SBC7_10752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_00 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_0RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_0LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_01 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_0RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_0LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_02 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_03 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_04 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_05 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_06 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RC1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_07 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RE_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LE_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_08 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_09 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1LC_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1RC_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_10 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1LC_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1RC_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_11 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1RB_0RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1LB_0LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_12 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1RB_0RB1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1LB_0LB1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_13 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1RB_0RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1LB_0LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10752_14 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LE_1LE0RE_0LF1RB_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RE_1RE0LE_0RF1LB_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
