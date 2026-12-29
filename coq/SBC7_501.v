(* SBC7_501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LB1LF_0LG0LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RB1RF_0RG0RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LF1LG_0RC1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RF1RG_0LC1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LF1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RF1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_03 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LF1LG_0RD1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RF1RG_0LD1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_04 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0LF1LG_0RF1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0RF1RG_0LF1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_05 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_0RF1LG_0LB1LF_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_0LF1RG_0RB1RF_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_06 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_1LF1LG_0RC1RC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_1RF1RG_0LC1LC_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RB_1RF1LG_---1LC_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LB_1LF1RG_---1RC_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_08 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RF_0LB1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LF_0RB1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_501_09 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_1LB1RF_0LF1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_1RB1LF_0RF1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_501_10 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LD_0LE1RB_1LF0RD_1LG1LA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RD_0RE1LB_1RF0LD_1RG1RA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_501_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LE_0LC0RF_1LC0RD_1RG1RA_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_501_12 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1LB1RB_0LB1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1RB1LB_0RB1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_501_13 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1LB1RB_0LF1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1RB1LB_0RF1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_501_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1LB1RF_0LB1LG_0RC1LE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1RB1LF_0RB1RG_0LC1RE_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
