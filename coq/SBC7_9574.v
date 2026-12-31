(* SBC7_9574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LA0LA_0LB0LG_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RA0RA_0RB0RG_0RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LB0LA_0LB0LG_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RB0RA_0RB0RG_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB0LG_1RD0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB0RG_1LD0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB0LG_1RD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB0RG_1LD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_04 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LD0LA_0LB1LG_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RD0RA_0RB1RG_1LD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LF0LA_0LB0LG_0LA0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RF0RA_0RB0RG_0RA0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB0LD_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB0RD_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LD_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RD_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LD_0LA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RD_0RA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9574_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0LG0LA_0LB1LD_0LA0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0RG0RA_0RB1RD_0RA0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
