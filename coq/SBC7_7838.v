(* SBC7_7838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_00 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1LE_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1RE_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_01 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE1RD_0LB1RF_0LG0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE1LD_0RB1LF_0RG0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_02 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB0LG_0LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB0RG_0RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_06 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_07 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_08 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_09 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7838_11 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RF_0LB---_0LC1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LF_0RB---_0RC1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_12 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_13 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7838_14 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
