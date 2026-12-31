(* SBC7_9246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_0RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_0LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_0RF1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_0LF1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_1RA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_1LA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_1RA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_1LA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_1RA1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_1LA1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_1RA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_1LA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RC_1RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LC_1LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_0RC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_0LC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_0RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_0LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_0RF1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_0LF1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_1RA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_1LA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_1RA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_1LA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD0RF_1RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD0LF_1LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD1RF_0RC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD1LF_0LC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_9246_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA0LG_0LD1RF_0RF1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA0RG_0RD1LF_0LF1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
