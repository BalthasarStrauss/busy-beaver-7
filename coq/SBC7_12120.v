(* SBC7_12120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_12120_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1LE_1LG1LE_1RD0RA_0RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1RE_1RG1RE_1LD0LA_0LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12120_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RC_1LG1LE_1RD0RA_0RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1LC_1RG1RE_1LD0LA_0LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12120_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RF_1LG1LE_1RD0RA_0RE---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1LF_1RG1RE_1LD0LA_0LE---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12120_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LC_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12120_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12120_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RF_0LB---_1LA0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RF_0LB0RF_0RG---_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12120_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LG_1RE---_1RF0LF_1LB0RC_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LB1RF_0LA0LB_0RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LG---_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LG---_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12120_13 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LG---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12120_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0RG---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.
