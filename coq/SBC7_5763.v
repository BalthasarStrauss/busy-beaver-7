(* SBC7_5763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_00 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RA0LD_1LC0LD_1RF1LC_0RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_01 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RA0LD_1LC0LG_1RF1LC_0RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_02 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RA0LD_1LC1LF_1RF1LC_0RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_03 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RA0LD_1LC1RB_1RF1LC_0RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5763_04 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RD1RC_1RE---_1RF0LB_1LF1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5763_05 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RD1RC_1RE---_1RF0LB_1LG1RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5763_06 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_07 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_5763_08 : ~halts (TM_from_str "1RB0RE_0LC1LF_1RC0RD_0LE1RA_1LB---_0LG1RG_1LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5763_09 : ~halts (TM_from_str "1RB0RE_0LC1LF_1RD1RC_1RE---_1RF0LB_0LG1RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5763_10 : ~halts (TM_from_str "1RB0RE_0LC1LF_1RG1LD_1LE1RG_0RB0LB_0LC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_1LG1RD_1RE1LG_0LB0RB_0RC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5763_11 : ~halts (TM_from_str "1RB0RE_0LC1LF_1RG1LD_1LE1RG_0RB0LF_0LC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_1LG1RD_1RE1LG_0LB0RF_0RC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5763_12 : ~halts (TM_from_str "1RB0RE_0LC1LG_---1LD_1RE0LF_0RC0RF_1LG1RA_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_---1RD_1LE0RF_0LC0LF_1RG1LA_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_13 : ~halts (TM_from_str "1RB0RE_0LC1LG_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5763_14 : ~halts (TM_from_str "1RB0RE_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
