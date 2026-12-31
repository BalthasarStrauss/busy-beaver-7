(* SBC7_9069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LG_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0LG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0RG0RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0LG0LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_1RG0RA_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_1LG0LA_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LF_0LG0RG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RF_0RG0LG_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LA0RA_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RA0LA_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9069_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LG0RA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RG0LA_0LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9069_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LG_0LG0RA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RG_0RG0LA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
