(* SBC7_8404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_01 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_02 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_03 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_04 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8404_05 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1LB_0LB0RG_0LC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1RB_0RB0LG_0RC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8404_06 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1LG_0LB0RB_0LC1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1RG_0RB0LB_0RC1LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8404_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1LG_0LB0RG_0LC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1RG_0RB0LG_0RC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_08 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_09 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1RC_0LB0RG_0LC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1LC_0RB0LG_0RC0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1RC_0LB0RG_0LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1LC_0RB0LG_0RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8404_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1RC_0LB0RG_0LC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1LC_0RB0LG_0RC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8404_12 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB0RE_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB0LE_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8404_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB1LC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB1RC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8404_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB1RC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB1LC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
