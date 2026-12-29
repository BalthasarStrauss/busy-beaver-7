(* SBC7_4118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4118_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4118_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LD_0LE0RD_1LA0RA_0LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RD_0RE0LD_1RA0LA_0RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_4118_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE0LD_0RE1LC_1RA1RA_0RC0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4118_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE0RD_0RG0LB_---1LA_1RG1LC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4118_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB0LG_1RB0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4118_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RE1LD_0LB0LG_1RB0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4118_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RF0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LF0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4118_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RF0LD_0LE0LC_1LC1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LF0RD_0RE0RC_1RC1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RG1LD_1LE0RA_1LA1LG_---0RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1LG1RD_1RE0LA_1RA1RG_---0LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LC_1RF0RA_1LC1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LC_1RF0RA_1LC1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LC_1RF0RA_1LC1RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LC_1RF0RA_1LC1RA_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LC_1RF0RA_1LC1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4118_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE1LG_1RF0RA_1LC1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
