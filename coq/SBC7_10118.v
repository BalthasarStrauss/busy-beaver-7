(* SBC7_10118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10118_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LE1RA_1LF0RF_0LG0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10118_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RG_1LE0RB_1RD1RA_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10118_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LC_1LE1RG_1RD0LA_---1LB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10118_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RA_0LE---_1RG0RF_0LE0LA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10118_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RA_0LE---_1RG0RF_0LE0LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_10118_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RB_1LC0RA_0LF0LB_0LG1LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10118_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RB_1LC0RA_0LF0LF_0LG1LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10118_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RB_1LC0RA_1LB0LF_0LG1LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10118_08 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RB_1LC0RA_1RF0LF_0LG1LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10118_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RB_1LC0RA_1RF0LG_0LE---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_10118_10 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LC_0LE0LC_1LA---_0LG0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RC_0RE0RC_1RA---_0RG0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10118_11 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LC_1RE1LC_0LA0RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10118_12 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LC_1RE1LC_1LB0RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10118_13 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RD_1RG0LE_1LC1RF_0LC---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LD_1LG0RE_1RC1LF_0RC---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10118_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LE_1LC1RA_1LD0LC_1RC0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RE_1RC1LA_1RD0RC_1LC0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.
