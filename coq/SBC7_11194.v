(* SBC7_11194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_00 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_01 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_02 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_03 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_04 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_05 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_06 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_07 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_08 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11194_09 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_10 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_11 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_12 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LD_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11194_13 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LG_1LE0RE_0LB1LC_1LA1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RG_1RE0LE_0RB1RC_1RA1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11194_14 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LG_1LE0RE_0LB1RC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RG_1RE0LE_0RB1LC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
