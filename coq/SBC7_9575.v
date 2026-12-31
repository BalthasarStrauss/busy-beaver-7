(* SBC7_9575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LD_0LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RD_0RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LD_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RD_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LG_0RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RG_0LD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RA0LA_0LB0LG_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LA0RA_0RB0RG_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RA0LA_0LB1LF_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LA0RA_0RB1RF_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RA0LA_0LB1LG_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LA0RA_0RB1RG_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RB0LA_0LB0LG_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LB0RA_0RB0RG_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RB0LA_0LB0LG_1RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LB0RA_0RB0RG_1LG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RB0LA_0LB1LG_1RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LB0RA_0RB1RG_1LG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RD0LA_0LB1LG_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LD0RA_0RB1RG_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RF0LA_0LB0LG_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LF0RA_0RB0RG_0RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RF0LA_0LB0LG_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LF0RA_0RB0RG_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RF0LA_0LB1LG_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LF0RA_0RB1RG_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_1LA0LA_0LB0LG_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_1RA0RA_0RB0RG_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9575_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_1LB0LA_0LB0LG_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_1RB0RA_0RB0RG_0RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
