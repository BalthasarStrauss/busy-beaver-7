(* SBC7_3734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_00 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_01 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_02 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB1LE_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_03 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB1LG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB1RF_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3734_05 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD---_0RE0RC_1RF1RB_1RG0LB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3734_06 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3734_07 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0RE_0LE---_1LF0RB_1LA0LF_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_0LD0LE_0RE---_1RF0LB_1RA0RF_1LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3734_08 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RF0LA_1LD1RF_1LA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3734_09 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RF0LE_1LD0LF_1LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3734_10 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RG0LE_1LD0LF_1LA---_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3734_11 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD0LE_1LA0RF_1LC0LE_1RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=11 *)
Lemma sbc7_3734_12 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD0LF_1RE0RC_1LC0RB_---0LB_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3734_13 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1LF_0RE0RC_1LB0RB_---0LG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3734_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
