(* SBC7_11366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11366_00 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RD0LC_0LE0RA_1LG1LF_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_1LD0RC_0RE0LA_1RG1RF_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_11366_01 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0RB_0LE0LG_1LF0RE_0RA---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0LB_0RE0RG_1RF0LE_0LA---_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_11366_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD1LC_0LE0LG_1LF0RE_0RA---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD1RC_0RE0RG_1RF0LE_0LA---_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11366_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_0RG0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11366_04 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_0RG0RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11366_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_0RG0RE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11366_06 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_0RG0RE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11366_07 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_0RG0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11366_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_1RE1RF_0RC0RD_1RG0RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11366_09 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1RD_0RF0LB_---0RA_1RA0RG_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11366_10 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1RD_0RF0LB_---0RC_1RA0RG_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=1 *)
Lemma sbc7_11366_11 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RF0LD_1LE0RC_0LC0LG_0RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RB_1LF0RD_1RE0LC_0RC0RG_0LD0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11366_12 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RF1LD_1LE0RG_0LC0LB_0RD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RB_1LF1RD_1RE0LG_0RC0RB_0LD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11366_13 : ~halts (TM_from_str "1RB1RD_1LC1LC_0LE0RD_0RF0LB_1RF0LB_1RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_11366_14 : ~halts (TM_from_str "1RB1RD_1LC1LC_0LE0RD_0RF0LB_1RF1LA_1RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
