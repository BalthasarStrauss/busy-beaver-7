(* SBC7_9659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_00 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RC_0LA0RG_0LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LC_0RA0LG_0RC1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9659_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RC_0LA0RG_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LC_0RA0LG_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RC_0LA0RG_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LC_0RA0LG_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RB_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LB_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RB_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LB_0LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RB_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LB_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LB_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_07 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9659_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE1RG_0LA---_0LC0RD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE1LG_0RA---_0RC0LD_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_09 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA0RE_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA0LE_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA0RE_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA0LE_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA0RG_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA0LG_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA0RG_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA0LG_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_13 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA1RB_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA1LB_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9659_14 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LG_1LE0RE_0LA1RB_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RG_1RE0LE_0RA1LB_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
