(* SBC7_10449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10449_00 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LG_0RA0LE_---1LF_0LA0LD_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RG_0LA0RE_---1RF_0RA0RD_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10449_01 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD---_1RE1RG_0LB1LE_0LE0RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10449_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LB0LA_1LD---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10449_03 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LB0LA_1LG---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10449_04 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LD0LA_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10449_05 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LD0LA_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10449_06 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LD0LA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10449_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LG0LA_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10449_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LG0LA_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10449_09 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_0LF---_1LG0LA_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10449_10 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_1LF---_1LD0LA_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10449_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RB_1RE1RA_1LF---_1LD0LA_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10449_12 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RC_1LE0RB_1RC0LB_0LA---_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10449_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD1RC_1LE0RB_---0LB_0LA1RE_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10449_14 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD0RD_1RF0LE_1LC0RD_0LA0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD0LD_1LF0RE_1RC0LD_0RA0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
