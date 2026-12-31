(* SBC7_9715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9715_00 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LG_0LA---_0LD0RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RG_0RA---_0RD0LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_01 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0RD_0LA---_0LG0RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0LD_0RA---_0RG0LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9715_02 : ~halts (TM_from_str "1RB1LF_0LC1LC_1RE0LD_0RC1LA_1LD1RD_0LC0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1LE0RD_0LC1RA_1RD1LD_0RC0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_03 : ~halts (TM_from_str "1RB1LF_0LC1LD_---0RD_1RE0LG_1LA1RB_1RF0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_---0LD_1LE0RG_1RA1LB_1LF0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_04 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA1RD_0RE0LC_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_05 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA1RD_0RE0RD_1LC1RB_0LG---_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA1LD_0LE0LD_1RC1LB_0RG---_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9715_06 : ~halts (TM_from_str "1RB1LF_0LC1LD_0RD1LA_1RE0LC_1LC1RC_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0LD1RA_1LE0RC_1RC1LC_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_07 : ~halts (TM_from_str "1RB1LF_0LC1LD_0RF0LD_1LE---_1RA0LB_1LD1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0LF0RD_1RE---_1LA0RB_1RD1LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_9715_08 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LA1RD_0RC0LE_1LF0RA_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RA1LD_0LC0RE_1RF0LA_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_09 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE1RD_0RC0LE_0LA0RA_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE1LD_0LC0RE_0RA0LA_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_10 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE1RD_0RC1LF_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE1LD_0LC1RF_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_11 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE1RD_0RC1RE_0LA---_0LG0RB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE1LD_0LC1LE_0RA---_0RG0LB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9715_12 : ~halts (TM_from_str "1RB1LF_0LC1LD_1RD1LB_0RE0RD_1LG0RF_1LC0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9715_13 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE---_1LC0RC_0LG0RB_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE---_1RC0LC_0RG0LB_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9715_14 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
