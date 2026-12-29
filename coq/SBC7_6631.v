(* SBC7_6631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6631_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1RA_0RF1LD_0LA---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6631_01 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1RA_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6631_02 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_0RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6631_03 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_1RB0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6631_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_1RB0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6631_05 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_1RB0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6631_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0RB0RB_0LF0RD_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6631_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RF_1RB0LB_0LD0RB_0RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6631_08 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LE0LB_1RF0LD_1RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6631_09 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LE0LB_1RF0LD_1RA0RF_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6631_10 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RE_1LE1RA_1RC0LF_1LC0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6631_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1LE0RB_0LA1RF_0LA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6631_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1LE0RB_0LA1RF_0LA0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6631_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD0RA_1LE---_0RB0LB_1RB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD0LA_1RE---_0LB0RB_1LB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6631_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD0RA_1LE---_0RB1LD_1RB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_1RD0LA_1RE---_0LB1RD_1LB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
