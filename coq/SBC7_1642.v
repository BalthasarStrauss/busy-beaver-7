(* SBC7_1642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1642_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LD_0LE0RG_1LF---_1RD1LB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD0RD_0RE0LG_1RF---_1LD1RB_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1642_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LD_1RE0LA_1RF---_0RG0RC_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1642_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0RA_1RE1RB_0RF0LB_1LC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1642_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0RA_1RE1RB_0RF1LB_1LC1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1642_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LC_1RD1RE_0RA0RF_1RA0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1642_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LC_1RD1RE_0RA0RF_1RE1RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1642_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LC_1RD1RE_0RA1RF_1LG1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1642_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_0LE---_0RF0LB_1LA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_0RE---_0LF0RB_1RA0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LA_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RA_0LF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LC_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RC_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LC_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RC_0LF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LF_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RF_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB0LA_0RF---_1RB0LF_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB0RA_0LF---_1LB0RF_0LF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1642_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LB1LG_0RF---_1RB0LA_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RB1RG_0LF---_1LB0RA_0LF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.
