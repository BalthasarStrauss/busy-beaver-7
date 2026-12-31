(* SBC7_9167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF0LB_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF0RB_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF0RC_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF0LC_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_02 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LB_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RB_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9167_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LB_0RC0LD_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RB_0LC0RD_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LD_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RD_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9167_05 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LF_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RF_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9167_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LF_0RC0LD_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RF_0LC0RD_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_07 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1LG_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1RG_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9167_08 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LA---_0LF1RG_0RC0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LG_0RA---_0RF1LG_0LC0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9167_09 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RB_1LB1RA_0LF1RE_0LA0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9167_10 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RB_1LB1RA_0LF1RF_0LA0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0001 d1a=01 *)
Lemma sbc7_9167_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD1RA_0LA0RB_0LF1RG_1LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_9167_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD1RA_0LA0RD_0LF1RG_1LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9167_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_0RD---_1RE1RF_1LD0LG_0RA0RE_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9167_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_0RD---_1RE1RF_1LD0LG_0RA0RE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
