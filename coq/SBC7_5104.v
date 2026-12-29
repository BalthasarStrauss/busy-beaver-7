(* SBC7_5104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5104_00 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5104_01 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5104_02 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5104_03 : ~halts (TM_from_str "1RB0RC_0LA0RC_0LD1RG_1RE1LF_0RF0LC_1LC0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_0RD1LG_1LE1RF_0LF0RC_1RC0LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5104_04 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1LB1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_05 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1LC1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5104_06 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_5104_07 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE0LB_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_08 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE0LC_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5104_09 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_10 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE0LE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_11 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_5104_12 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE1RF_0LF0RG_1LG1LB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_13 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE1RF_0LF0RG_1LG1LC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5104_14 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD---_1RE1RF_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
