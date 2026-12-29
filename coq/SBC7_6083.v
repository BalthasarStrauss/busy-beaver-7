(* SBC7_6083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6083_00 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD---_0LE0RG_1RG0LB_1RG1LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6083_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD---_1RE1RA_1LF0RD_1RG0LF_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_6083_02 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD0RC_1LE0RB_0LC0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6083_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RA_1RE1RF_1LD0RC_---0LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6083_04 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD---_0RA1RE_0RF0LG_1RG1RD_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6083_05 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD---_0RG0LE_1LF0RB_1RG0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6083_06 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD---_0RG0LE_1LF1LF_1RG0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6083_07 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD---_0RG1LA_1LF0LE_1RG0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6083_08 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD0LE_0LF1LE_0RA0LC_1RG---_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6083_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1LC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6083_10 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD---_1RG1LA_0RG0LF_1RA0LC_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6083_11 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD---_1RG1LA_0RG0LF_1RA0LC_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6083_12 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD---_1RG1LA_0RG0LF_1RA0LE_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6083_13 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LB_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RB_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6083_14 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LB_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RB_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
