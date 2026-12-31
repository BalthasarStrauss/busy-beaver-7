(* SBC7_9132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LF_0RG0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RF_0LG0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1RB_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1LB_0LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1RB_0RC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1LB_0LC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1RB_0RG0LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1LB_0LG0RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1RB_0RG0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1LB_0LG0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0RF1LD_0LB1LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0LF1RD_0RB1RF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_1LF0LB_0LA0RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_1RF0RB_0RA0LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_1LF0LB_0RE0RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_1RF0RB_0LE0LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_1LF0RC_0LA0RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_1RF0LC_0RA0LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_1LF1LA_0LA0RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_1RF1RA_0RA0LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9132_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_1LF1LD_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_1RF1RD_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
