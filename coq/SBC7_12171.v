(* SBC7_12171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12171_00 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD1RF_1RA1LE_1RG0LD_1RE0RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12171_01 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LE_1RE0RC_0RF0LA_1RG---_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12171_02 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD0RG_1RG1LE_0LD1LF_0RC---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12171_03 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD0RG_1RG1LE_0RB1LF_0RC---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12171_04 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LC_1RE1LC_0RA0RE_0RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12171_05 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LE_1RE1LC_0RA---_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12171_06 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LE_1RE1LC_0RA---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12171_07 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LE_1RG1LC_0RF---_0RC0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12171_08 : ~halts (TM_from_str "1RB1RF_1RC1LC_0RD0LC_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12171_09 : ~halts (TM_from_str "1RB1RF_1RC1LC_0RD0LF_1RE0RD_1RF1RG_1LB0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12171_10 : ~halts (TM_from_str "1RB1RF_1RC1LC_0RD1RE_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12171_11 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LC0LD_1LE0LB_1LF0RA_1RE0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RC0RD_1RE0RB_1RF0LA_1LE0RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12171_12 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LC0LD_1LE0LB_1LF0RA_1RE1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RC0RD_1RE0RB_1RF0LA_1LE1RG_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12171_13 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LC0LD_1LE0LB_1LF0RA_1RE1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RC0RD_1RE0RB_1RF0LA_1LE1LG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12171_14 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LC0LD_1LE0LB_1LF0RA_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RC0RD_1RE0RB_1RF0LA_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.
