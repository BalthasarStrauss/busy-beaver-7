(* SBC7_9636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9636_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0LA_1RF1LE_0LC1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9636_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0LA_1RF1LE_0LC1RE_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9636_02 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LD0LA_1RG1LE_0LC0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9636_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LE1RF_0LB1RF_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9636_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LG_1LE1RB_0LB1RF_0RC0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9636_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LD1LE_0LG0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD1LC_1RD1RE_0RG0RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9636_06 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LD1LE_1LG0LF_1LB0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD1LC_1RD1RE_1RG0RF_1RB0RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9636_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RC0LA_1LG1RF_0RB0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9636_08 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LG_0RC0LA_1LF0RE_0LA---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9636_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RA_1RG0RE_1LF0LE_1LB1LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9636_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RB_1RG0RE_1LF1RD_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9636_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RB_1RG0RE_1LF1RE_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9636_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RB_1RG1LE_1LF1RE_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9636_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RB_1RG1RE_1LF1RD_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9636_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RB_1RG1RE_1LF1RE_0LA0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.
