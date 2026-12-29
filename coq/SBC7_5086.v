(* SBC7_5086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5086_00 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RC_1LE1RG_1RA1LF_0LD0LG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_01 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RE_1RE0LE_0RF0LG_1LG1RF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_5086_02 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE0LD_1LF1LD_1RA1LC_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0LG_1RE0RD_1RF1RD_1LA1RC_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5086_03 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE1RA_1LF0LE_1RG1LE_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_04 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1RE1RA_1LF0LE_1RG1LE_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5086_05 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF0LA_0LC1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF0RA_0RC1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_06 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1RD_0LC0RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1LD_0RC0LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1RD_0LC0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1RD_0LC1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1LD_0RC1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5086_09 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1RD_0LC1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1LD_0RC1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5086_10 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RB_1LE0RA_1LF0LE_1LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LB_1RE0LA_1RF0RE_1RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_5086_11 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RB_1LE1RG_1RA1LF_0LD0LD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5086_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RB_1LE1RG_1RA1LF_0LD0LG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5086_13 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RG_0LD0LE_1RF1LE_1RC1LD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5086_14 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RG_0LE1RE_1RC1LF_1LD0LE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
