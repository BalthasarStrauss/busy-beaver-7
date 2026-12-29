(* SBC7_498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_498_00 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RG1RA_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_498_01 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RG1RA_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_498_02 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_1LB1LF_1LF0LA_0LD0LA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_1RB1RF_1RF0RA_0RD0RA_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_498_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_1LB1LF_1LF0LA_0LD0LG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_1RB1RF_1RF0RA_0RD0RG_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_498_04 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_1LB1LF_1LF0RF_0LD0LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_1RB1RF_1RF0LF_0RD0RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_498_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_1LE1LG_0LF1LC_1RA0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_1RE1RG_0RF1RC_1LA0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_498_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LD_1RE0LG_1RF0RE_1RG0RA_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_498_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LE_1LB0LB_1LF0LD_0LA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RE_1RB0RB_1RF0RD_0RA0LG_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_498_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RB_0RB1LF_0LD1RC_0LG0LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LB_0LB1RF_0RD1LC_0RG0RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_498_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RD_0RB0LB_0LF0LC_0LG0RB_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LD_0LB0RB_0RF0RC_0RG0LB_1LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_498_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RE_1RB1LD_0RF0LD_0RG0RB_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_498_11 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA0LG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_498_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA0LG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_498_13 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_498_14 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LE0RA_0LF0RD_1RA0LG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
