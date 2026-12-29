(* SBC7_7362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7362_00 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_1RD1RE_0RF0RG_0RB0LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7362_01 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7362_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_1RD1RE_0RF0RG_1RB0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7362_03 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LC_1RD1RE_0RF0RG_1RB0LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7362_04 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1LE0LB_1RF1LC_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RD_1RE0RB_1LF1RC_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7362_05 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1RE1RG_1RF0RC_0RA0RD_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7362_06 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1RE1RG_1RF1RE_0RA0RD_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7362_07 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1RE1RG_1RF1RE_0RA0RD_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7362_08 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1RE1RG_1RF1RE_0RA0RD_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_09 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG0RF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG0LF_1LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_10 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_11 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG0RF_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG0LF_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_12 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG1RD_1LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_13 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG1LD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG1RD_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7362_14 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_0RE0LB_1LF0RF_0LG1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RF_0LE0RB_1RF0LF_0RG1RD_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
