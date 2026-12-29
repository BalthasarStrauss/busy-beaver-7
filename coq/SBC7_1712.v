(* SBC7_1712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_1712_00 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RB_0LE1RA_1LF0LA_0RE0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=011 *)
Lemma sbc7_1712_01 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LA_1RE0LE_0RB0LF_1LD1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1712_02 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RB_1RE0LD_1RF0LA_0RE1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1712_03 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1LC_1LC1RE_1RF0RD_1RG0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1712_04 : ~halts (TM_from_str "1RB0LC_0LA---_0LD---_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_1712_05 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0LB_1RE1LF_0RF0RG_1LC0RG_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0RB_1LE1RF_0LF0LG_1RC0LG_1RG1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1712_06 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0LG_1LE0RE_1RF0LC_1RD0RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0RG_1RE0LE_1LF0RC_1LD0LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1712_07 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0LG_1LE0RF_0RD1LG_1RD1RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0RG_1RE0LF_0LD1RG_1LD1LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1712_08 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0LG_1RE1LF_0RF0LG_1LC0RC_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0RG_1LE1RF_0LF0RG_1RC0LC_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1712_09 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RC_1RE1LG_0RF1LB_1LC0RC_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LC_1LE1RG_0LF1RB_1RC0LC_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1712_10 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RC_1RE1LG_0RF1LB_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LC_1LE1RG_0LF1RB_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1712_11 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RC_1RE1LG_0RF1RB_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LC_1LE1RG_0LF1LB_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1712_12 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RD_1RE1LG_0RF0RB_1LC1RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LD_1LE1RG_0LF0LB_1RC1LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1712_13 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RD_1RE1LG_0RF0RB_1LC1RE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LD_1LE1RG_0LF0LB_1RC1LE_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1712_14 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RD_1RE1LG_0RF1RB_1LC1RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LD_1LE1RG_0LF1LB_1RC1LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
