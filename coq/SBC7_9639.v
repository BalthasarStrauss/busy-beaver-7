(* SBC7_9639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9639_00 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LD_1LE1RG_0LB0RC_0LA---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9639_01 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LE_1LE1RB_0LB0RG_0LA---_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9639_02 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RB_1LE1RA_0LB0LG_0LG---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9639_03 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RB_1LE1RA_0LB0LG_1RA---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9639_04 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD---_1RA1LD_0RB0LD_1RE0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_9639_05 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LA_1LA0LA_1LD0RB_1RE0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9639_06 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0LG_---0LA_1LF1RC_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0RG_---0RA_1RF1LC_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9639_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_---0LA_1LB1LF_1RG1RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9639_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_---0LA_1LB1LF_1RG1RD_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_9639_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_---0LA_1LB1LF_1RG1RD_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_9639_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_---0LA_1LB1LF_1RG1RD_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9639_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RA_1RD1RA_0RB0LA_0LG---_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9639_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1LG_1RE1LE_0LC0RA_0RE1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9639_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RA_---1RE_0LF0LA_1RG0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_9639_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_0LC1RF_0LC1LE_0RG0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.
