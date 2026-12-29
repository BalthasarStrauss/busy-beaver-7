(* SBC7_5416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF0RD_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF1LF_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1RD1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RD1LE_1LF0LD_1LG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RD1LE_1LF0LD_1RG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RE1LE_1LF0LD_1LG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_07 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RE1LE_1LF0LD_1RG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_08 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1RF1LE_0LF0LD_1RG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_09 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1RF1LE_1LF0LD_1LG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5416_10 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_1RF1LE_1LF0LD_1RG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5416_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RE_1LF0RB_0LD1LA_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LE_1RF0LB_0RD1RA_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_5416_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RF_---0LE_1LB1RC_1RG0RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_5416_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RF_---0LE_1LB1RE_1RG0RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=110 d1a=- *)
Lemma sbc7_5416_14 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RG_1LF0LE_0LF---_1LG1LB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
