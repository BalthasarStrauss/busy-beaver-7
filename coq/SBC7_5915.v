(* SBC7_5915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LC0LD_1LE1RG_1RB0LF_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RC0RD_1RE1LG_1LB0RF_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LC0LD_1LE1RG_1RB0LF_1LD0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RC0RD_1RE1LG_1LB0RF_1RD0LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LC0LD_1LE1RG_1RF0LF_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RC0RD_1RE1LG_1LF0RF_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5915_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LC_0RE1LF_1LA0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RC_0LE1RF_1RA0LE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LE0RG_1RB0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RE0LG_1LB0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LE0RG_1RB0LF_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RE0LG_1LB0RF_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LD_1LE0RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RD_1RE0LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5915_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA0LG_1RD0RF_1LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA0RG_1LD0LF_1RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5915_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA0LG_1RD1RF_0RA0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA0RG_1LD1LF_0LA0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5915_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA0LG_1RD1RF_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA0RG_1LD1LF_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5915_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA0LG_1RD1RF_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA0RG_1LD1LF_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5915_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA0LG_1RF0RF_1LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA0RG_1LF0LF_1RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1RD_---1LE_1RB0LF_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1LD_---1RE_1LB0RF_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1RD_---1LE_1RB0LF_1LG0RE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1LD_---1RE_1LB0RF_1RG0LE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5915_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA1RG_1RB1LC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA1LG_1LB1RC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
