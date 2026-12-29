(* SBC7_5697.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5697) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_01 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5697_02 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_04 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RC_0LB1RG_0LC1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LC_0RB1LG_0RC1RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_05 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0LG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0RG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_06 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_07 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RC_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_08 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LE_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RE_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_09 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1LG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1RG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_10 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5697_11 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0LE_1LE1RG_0LB---_0LG0LC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0RE_1RE1LG_0RB---_0RG0RC_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G B G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5697_12 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0RF_1LE1RB_1LC1LA_---0LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0LF_1RE1LB_1RC1RA_---0RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5697_13 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD1LA_1LE1RC_0LB---_0LC0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD1RA_1RE1LC_0RB---_0RC0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5697_14 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD1LA_1LE1RC_0LB---_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD1RA_1RE1LC_0RB---_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
