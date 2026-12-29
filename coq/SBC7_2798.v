(* SBC7_2798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_2798_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RE0LD_0LC1LA_1RF0RA_0RG---_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2798_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LD_1RA1RE_0LE0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2798_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LD_1RA1RE_0RD0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2798_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LD_1RA1RE_1RA0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2798_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LD_1RA1RF_1RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2798_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LD_1RA1RF_1RA0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2798_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LF0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RF0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2798_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_1LE1RF_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---0RD_1RE1LF_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
