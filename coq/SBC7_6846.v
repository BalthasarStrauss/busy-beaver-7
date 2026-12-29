(* SBC7_6846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6846_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0RE1LE_0LF0LD_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6846_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0RF1LE_0LF1LE_1RF1RA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6846_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RE0LE_1RF1RC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6846_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RE1LD_1RF1LB_0RA1RA_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6846_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RF1LE_0LF1LE_1RD1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6846_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RG0LE_0RF1RC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6846_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RG0LE_1RF1RC_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6846_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RG1LE_0LF0LD_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6846_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RG1LE_0LF1LD_1RA1RA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6846_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RG1LE_1RE1LF_1RB1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6846_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LA_---1LE_0LF1LE_1RF1RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6846_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LE_0LE1LE_1LB1RF_0RA---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6846_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LE_1LE1RE_1RF1RC_0RG0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6846_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RA_1RB0LE_1LF0RA_0LB0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LA_1LB0RE_1RF0LA_0RB0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6846_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RA_1RB0LE_1LF0RD_0LB0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LA_1LB0RE_1RF0LD_0RB0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
