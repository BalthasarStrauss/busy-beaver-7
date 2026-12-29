(* SBC7_2053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RE_1RB1LG_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LE_1LB1RG_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RE_1RB1LG_1RB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LE_1LB1RG_1LB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2053_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_1RE1RE_1RB0RD_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_1LE1LE_1LB0LD_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2053_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_1RE1RE_1RB0RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_1LE1LE_1LB0LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2053_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_0LA---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_0RA---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2053_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_0LA---_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_0RA---_0LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2053_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_0LA---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_0RA---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2053_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_1LD---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_1RD---_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_1LD---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_1RD---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2053_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LA_1LD---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RA_1RD---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LE_0LA---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RE_0RA---_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LE_0LA---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RE_0RA---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2053_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LE_0LA---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RE_0RA---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2053_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_0RF0LE_0LA---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_0LF0RE_0RA---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.
