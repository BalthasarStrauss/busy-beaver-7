(* SBC7_1664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_1664_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_0RB---_1LB1LF_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_0LB---_1RB1RF_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_1664_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_0RB---_1LF1LF_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_0LB---_1RF1RF_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_1664_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1RC0RF_0RA0RF_1RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_1664_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LA---_1LF1LF_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RA---_1RF1RF_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1664_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_0LE1LA_0RF0RG_1RB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RC_0RE1RA_0LF0LG_1LB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1664_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_0LE1LA_0RF0RG_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RC_0RE1RA_0LF0LG_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1664_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_1RA0LG_0RF---_0RD1RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RC_1LA0RG_0LF---_0LD1LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_1664_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG1RD_---0RE_0LF0RB_0RB0RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG1LD_---0LE_0RF0LB_0LB0LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_1664_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG1RD_---0RE_0LF0RB_1LB0RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG1LD_---0LE_0RF0LB_1RB0LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1664_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB0LB_0RA0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1664_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB1LD_0RA0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1664_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB1LE_0RA0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1664_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_1RC0LB_0RA0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1664_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_1RC0LB_0RA0RF_1RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1664_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1RD_0LB1LD_0RA0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
