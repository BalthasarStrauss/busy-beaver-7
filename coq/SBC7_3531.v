(* SBC7_3531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_00 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA0LG_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA0RG_1LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_01 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_02 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_03 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_04 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_05 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LG_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RG_1LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_06 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LG0RD_1LG0LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RG0LD_1RG0RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_07 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LG0RD_1LG1LD_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RG0LD_1RG1RD_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_08 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LG0RD_1LG1RA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RG0LD_1RG1LA_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_09 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LF_0LG0RD_1LG1RB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RF_0RG0LD_1RG1LB_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_10 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0LD_1RA1LG_0LD0RF_1RA---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0RD_1LA1RG_0RD0LF_1LA---_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_11 : ~halts (TM_from_str "1RB0LE_1LC0LE_---0RD_0LA1LE_0LF0RG_1RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---0LD_0RA1RE_0RF0LG_1LA1RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100011 d1=101111 d1a=1011 *)
Lemma sbc7_3531_12 : ~halts (TM_from_str "1RB0LE_1LC0LE_---1LD_1LA0LB_0LD1LF_0RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_---1RD_1RA0RB_0RD1RF_0LG0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1;0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_13 : ~halts (TM_from_str "1RB0LE_1LC0LE_0LA0LD_1RA1LF_0LD0RD_0RG1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0RA0RD_1LA1RF_0RD0LD_0LG1LF_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3531_14 : ~halts (TM_from_str "1RB0LE_1LC0LE_0LC0LD_1RA1LF_1RC0RD_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0RC0RD_1LA1RF_1LC0LD_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
