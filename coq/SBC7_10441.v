(* SBC7_10441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10441_00 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LC_1LE1RF_0LB1RC_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_01 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_1RA---_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10441_02 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_03 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_1RA---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_04 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LF_1LE1RG_0LB0RC_1LE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_05 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LF_1LE1RG_0LB0RC_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_06 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LF_1RE1RG_0LB0RC_1LE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_07 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LF_1RE1RG_0LB0RC_1RE---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_08 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1RE1RG_0LB0RF_---0LD_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10441_09 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1RE1RG_0LB1RF_---0LB_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10441_10 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RF_---0LB_1LB1RD_1RG1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10441_11 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1LG_1LA0LD_---0LF_1RB0RA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1RG_1RA0RD_---0RF_1LB0LA_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_12 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_13 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10441_14 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
