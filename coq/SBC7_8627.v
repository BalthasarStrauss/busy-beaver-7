(* SBC7_8627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1LB_0RB1LD_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB0LB_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8627_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RG_0RB1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF0LB_0RC0LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF0RB_0LC0RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF0LB_0RC0LD_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF0RB_0LC0RD_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LB_0RC0LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RB_0LC0RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8627_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LB_0RC0LD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RB_0LC0RD_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8627_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LB_0RC0LD_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RB_0LC0RD_0LE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8627_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LD_0RC0LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RD_0LC0RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8627_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LF_0RC0LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RF_0LC0RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8627_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LF_0RC0LD_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RF_0LC0RD_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
