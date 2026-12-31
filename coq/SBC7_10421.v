(* SBC7_10421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10421_00 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD0RB_1LE0RA_0LF---_1RB0LA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_10421_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD0RB_1LE0RA_0LF---_1RB0LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10421_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1LF_1LE1RA_0LF---_0LA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_10421_03 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1RC_1LE0RB_0RE1LF_0LA---_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10421_04 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10421_05 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10421_06 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10421_07 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA1RG_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10421_08 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LC0LD_0RF0RF_1RG---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_10421_09 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB1RE_---0LE_1RF1LG_0RG0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10421_10 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0LD_0LA0RE_1RB1LF_0LA---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0RD_0RA0LE_1LB1RF_0RA---_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10421_11 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0LD_0LA0RE_1RB1LF_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0RD_0RA0LE_1LB1RF_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10421_12 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10421_13 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10421_14 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA1RG_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.
