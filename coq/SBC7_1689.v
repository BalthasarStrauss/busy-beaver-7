(* SBC7_1689.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1689) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1689_00 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RE_---0LA_1RF1RB_1RA0RB_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1689_01 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1LE_0RE0LA_1RA0RF_1RC1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_1689_02 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RE_---0LA_0RF1RD_1RA0RB_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1689_03 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RE_0RC0LA_0RF---_1RA0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1689_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RE_0RC0LA_0RF---_1RA0RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1689_05 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD0RG_1LE1LG_0LF0LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_1689_06 : ~halts (TM_from_str "1RB0LB_1RC0RA_1LD0LE_0RB0LC_1LA1RF_1RG---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=11111 *)
Lemma sbc7_1689_07 : ~halts (TM_from_str "1RB0LB_1RC0RA_1LD1LE_0LA1LC_0LB0RF_0LE0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LA_1RD1RE_0RA1RC_0RB0LF_0RE0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_1689_08 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RE_1LD1LC_1LA0LF_1LG1RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=01 *)
Lemma sbc7_1689_09 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RF_1LE0LG_---0LF_1LA0LD_0LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1689_10 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LG_0LF0LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1689_11 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LG_0LG0LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1689_12 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LG_1LF0LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1689_13 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LG_1RB0LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1689_14 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RG_1LE1LG_1RB0LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
