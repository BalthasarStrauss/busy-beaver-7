(* SBC7_5045.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5045) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_00 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1LG_0LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1RG_0RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_01 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1LG_0LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1RG_0RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_02 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1LG_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1RG_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_03 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1LG_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1RG_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5045_04 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1LG_0LC1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1RG_0RC1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_05 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1RG_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1LG_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_06 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RC_0LB1RG_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LC_0RB1LG_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_07 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_08 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LD_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_09 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5045_10 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LC_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RC_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_11 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RE_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5045_12 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5045_13 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1LG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5045_14 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_0LE0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
