(* SBC7_168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_168_00 : ~halts (TM_from_str "1RB---_0LC0LA_0LF0RD_1RE1LD_1LF0RG_1LG0LC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RF0LD_1LE1RD_1RF0LG_1RG0RC_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_168_01 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE1LB_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_168_02 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0RD_0RE1LB_1RF1LE_1LC0RD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RG0LD_0LE1RB_1LF1RE_1RC0LD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_168_03 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0RD_0RE1LB_1RF1LE_1LG0RD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RG0LD_0LE1RB_1LF1RE_1RG0LD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_168_04 : ~halts (TM_from_str "1RB---_0LC0LA_1LB0RD_1LE0LA_1RF0LD_1LG0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1RB0LD_1RE0RA_1LF0RD_1RG0LE_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_168_05 : ~halts (TM_from_str "1RB---_0LC0LA_1RD0LD_0RE1LB_1LB1RF_0RG1RD_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_168_06 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LB_1LB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RB_1RB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_168_07 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_168_08 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LB_1LG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RB_1RG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_168_09 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LB_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RB_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_168_10 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_168_11 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LB1LC_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RB1RC_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_168_12 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_168_13 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_168_14 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG1LC_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG1RC_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
