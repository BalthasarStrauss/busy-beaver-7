(* SBC7_5080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_00 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RF_0LE1RA_1RF1LD_0RG1LE_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_01 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RF_0LE1RA_1RF1LD_0RG1LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_02 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RF_0LE1RA_1RF1LD_0RG1LF_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5080_03 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RF_1RC0LE_1LD1RG_1RG1LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_04 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1LE_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1RE_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_05 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RB_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LB_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_06 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RB_1RE1LG_0RF0LC_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LB_1LE1RG_0LF0RC_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5080_07 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RD_0RE0LF_1LF1RA_1LG0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LD_0LE0RF_1RF1LA_1RG0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_08 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RE_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LE_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_09 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RF_1RE1LG_1LC0RC_0RE0LC_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LF_1LE1RG_1RC0LC_0LE0RC_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5080_10 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RG_1RE1LF_0RF0LC_1LC0RC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LG_1LE1RF_0LF0RC_1RC0LC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5080_11 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LA_1RE0LE_1LF0RG_1LD0LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5080_12 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LA_1RE0LE_1LF0RG_1LD1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5080_13 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LC_1LE1RG_0LF0RB_1RC0LC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5080_14 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LC_1LE1RG_0LF1RB_1RC0LC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
