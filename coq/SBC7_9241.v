(* SBC7_9241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0LA1LG_0LG0LC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9241_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0LA1LG_0LG0LC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0LA1LG_0RC0LC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA---_0LA1LG_0RC0LC_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LC_0LA1LG_0RC---_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9241_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LD_1LC0RF_---1RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LA_0RA0RD_1RC0LF_---1LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9241_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LE_0LA1LG_0RC---_0RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9241_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LE_0LA1RD_0LF0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LA1LG_0RC---_0RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9241_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0LG_0LC1RD_0RF0RB_---0LB") c0.
Proof. solve_sbc7_vm 25000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;1;0;1] [1] [0;1;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9241_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RG_0LA0LG_0RC---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9241_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RG_0LA1RD_0LC---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9241_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RG_0LA1RD_0LC---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9241_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RG_0LA0RB_0LG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9241_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LE---_0LA0LF_0RG1RD_1RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
