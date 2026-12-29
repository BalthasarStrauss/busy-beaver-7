(* SBC7_4116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1LD_1RA1RE_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1LD_1RA1RG_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4116_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1LG_1RF1LB_0RA1LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_---1RD_0RE1RG_1LF1RB_0LA1RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1RD_0LE1LD_1RA1RE_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1RD_0LE1LD_1RA1RG_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=0011 d1a=001 *)
Lemma sbc7_4116_05 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0LD_0LE1LE_1LA1LG_0RE0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0RA0RD_0RE1RE_1RA1RG_0LE0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=0011 d1a=001 *)
Lemma sbc7_4116_06 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0LD_0LE1LE_1LA1LG_1RF0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0RA0RD_0RE1RE_1RA1RG_1LF0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_07 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1LD_0LE1LD_1RA---_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1LD_0LE1LD_1RA---_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1LD_0LE1LD_1RA---_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1RD_0LE1LD_1RA---_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1RD_0LE1LD_1RA---_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4116_12 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA1RD_0LE1LD_1RA---_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_4116_13 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE0LD_0RB0LG_1RD0LB_0RE0LB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_4116_14 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE1LD_0RE0RE_1RA0LB_1RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
