(* SBC7_9089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0LA1RG_0LA0RB_1LD0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0LA1RG_0LA0RB_1LD1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0RA---_0LA0LD_0RG1RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9089_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0RA---_0LA0LD_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9089_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0RA1RG_0LA0RB_1RD0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_1RE---_0LA1LB_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---0LB_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---1LD_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---1LD_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9089_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LA0RB_0RF1RB_---1LD_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9089_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0LE0RA_0LF0RD_1RA0LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9089_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0RE0RA_0LB1LF_0LA---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LG_0LE0LA_0RB1RF_0RA---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9089_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RG_0RE0RC_0LB1LF_0LA---_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LG_0LE0LC_0RB1RF_0RA---_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
