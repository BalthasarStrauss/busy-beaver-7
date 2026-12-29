(* SBC7_113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_113_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RE1LD_1RE0LE_0RB1LF_0LD0RE_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_113_01 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_0RG0LD_1LA0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_0LG0RD_1RA0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_113_02 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_1RE0LF_0LG0RF_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_1LE0RF_0RG0LF_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_113_03 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_1RE0LF_1RB0RF_1RE0LC_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_1LE0RF_1LB0LF_1LE0RC_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_113_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_0RB1LE_0LF0RD_1RD0LD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_113_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LE1LC_0RB1RF_1RB1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_113_06 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0RB0LD_0RB1LF_0LC0RE_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_113_07 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1RC1LC_1RB1LF_0RG0LC_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_113_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_0LB0LG_0RA0RF_0LE1RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_113_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_0LF1RE_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_113_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_0LF1RA_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_113_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_1RC1RF_1LB1RA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_113_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LG_1RC1LC_1RB0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_113_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1RD_0RB1LC_0RD1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_113_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_1LE1LC_0RD1RC_0RD1RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
