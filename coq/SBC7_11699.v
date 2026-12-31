(* SBC7_11699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11699_00 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1RG_1RE1LE_0LF0RA_1LD0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1LG_1LE1RE_0RF0LA_1RD0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11699_01 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RB1LD_1LE1LG_1RA0LF_0LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1LB1RD_1RE1RG_1LA0RF_0RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11699_02 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RD0LF_---0RA_1RB0RG_0LE0RC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1LD0RF_---0LA_1LB0LG_0RE0LC_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_11699_03 : ~halts (TM_from_str "1RB1RE_1LB1RC_---0RD_0RE0RB_1LF0RB_0LG1LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_---0LD_0LE0LB_1RF0LB_0RG1RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_11699_04 : ~halts (TM_from_str "1RB1RE_1LB1RC_---0RD_0RE1LD_1LF0RB_0LG1LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_---0LD_0LE1RD_1RF0LB_0RG1RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_11699_05 : ~halts (TM_from_str "1RB1RE_1LB1RC_---0RD_0RE1RF_1LF0RB_0LG1LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_---0LD_0LE1LF_1RF0LB_0RG1RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11699_06 : ~halts (TM_from_str "1RB1RE_1LB1RC_0LE0LD_0LC1RC_1RF1LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11699_07 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RF1RD_0LE0LC_1RG1LD_1RD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_11699_08 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LA0LD_---1LE_1RF0LC_0RG0RF_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11699_09 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RF1LD_0LC1RE_0RG0LC_0RA---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11699_10 : ~halts (TM_from_str "1RB1RE_1LC---_0LB1LD_1RA1LD_0RG0RF_0RE1RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11699_11 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_0LC0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11699_12 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_0LC0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11699_13 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_0LE0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11699_14 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_0LE0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
