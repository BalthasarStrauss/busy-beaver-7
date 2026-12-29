(* SBC7_7331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=011001 d1a=- *)
Lemma sbc7_7331_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RA1LD_1RE0LF_---1RD_0LA0RG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=1 *)
Lemma sbc7_7331_01 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD0LC_0LE0RG_1RF1LD_1RA---_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_7331_02 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RE0LD_1LE0RF_0RD1RA_0LB---_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7331_03 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RE1LD_0LB0LB_1RA0RF_1RB---_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7331_04 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RF1LD_0LE0RC_1LC0LE_1RA0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7331_05 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RF1LD_1RE0RE_1LC0LA_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7331_06 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RF1LD_1RE1LD_0RF0LA_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7331_07 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RF1LD_1RE1RE_0RF0LA_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7331_08 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RF1RD_1RE1LD_0RF0LA_1RA0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7331_09 : ~halts (TM_from_str "1RB1LB_1RC---_0LC0LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7331_10 : ~halts (TM_from_str "1RB1LB_1RC---_0LD0LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7331_11 : ~halts (TM_from_str "1RB1LB_1RC---_0LD0LG_1RF0LE_0LA0RD_1LA1RG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_0RD0RG_1LF0RE_0RA0LD_1RA1LG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7331_12 : ~halts (TM_from_str "1RB1LB_1RC---_0LD0RC_1RF1LE_0LF0LA_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_0RD0LC_1LF1RE_0RF0RA_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7331_13 : ~halts (TM_from_str "1RB1LB_1RC---_0LD1RF_1RF1LE_0LF0LA_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_0RD1LF_1LF1RE_0RF0RA_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7331_14 : ~halts (TM_from_str "1RB1LB_1RC---_0LD1RF_1RG1LE_0LF0LA_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_0RD1LF_1LG1RE_0RF0RA_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
