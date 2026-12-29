(* SBC7_2051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2051_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LB_1RG0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RB_1LG0RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2051_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LB_1RG0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RB_1LG0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2051_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LB_1RG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RB_1LG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RB0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LB0RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RB0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LB0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RB0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LB0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RG0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LG0RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RG0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LG0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_0RF1RE_1RB0LG_1RG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_0LF1LE_1LB0RG_1LG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LA_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RA_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2051_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LA_1RB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RA_1LB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LA_1RG0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RA_1LG0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LE_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RE_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2051_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LE_1RB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RE_1LB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2051_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LE_1RG0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RE_1LG0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
