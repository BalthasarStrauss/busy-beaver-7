(* SBC7_904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_00 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_0RE0LE_1LF1LB_1LC0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_0LE0RE_1RF1RB_1RC0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_01 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1RC0LE_1LF1LB_1LC0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1LC0RE_1RF1RB_1RC0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_904_02 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_0RB0LE_1LG1LB_0LD1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_0LB0RE_1RG1RB_0RD1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_03 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_0RB1LE_1RG0LA_0LD1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_0LB1RE_1LG0RA_0RD1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_904_04 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RB_0RG0LB_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LB_0LG0RB_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_904_05 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RB_0RG0LB_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LB_0LG0RB_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_06 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RB_0RG0LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LB_0LG0RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_07 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RF_0RG0LB_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LF_0LG0RB_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_08 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RF_1LF0LE_0LD0RF_0RG0LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LF_1RF0RE_0RD0LF_0LG0RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_09 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1LE0LD_1RF0LD_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_10 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1LG0LE_0LD0RF_1RC1LB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LG_1RG0RE_0RD0LF_1LC1RB_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_11 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1LG0LE_0LD0RF_1RC1LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LG_1RG0RE_0RD0LF_1LC1RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_904_12 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1LG0LE_0LD0RF_1RC1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LG_1RG0RE_0RD0LF_1LC1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_13 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1RE0LD_0LF0RB_1RB1LD_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_904_14 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RG_1RF0LE_1LD0LE_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
