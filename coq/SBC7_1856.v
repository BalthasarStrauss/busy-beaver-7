(* SBC7_1856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1856_00 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1RD_0LB1RA_0RF---_0RG0RE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1856_01 : ~halts (TM_from_str "1RB0LC_0LC1LE_1LA0LD_1LB0RF_---1RD_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1856_02 : ~halts (TM_from_str "1RB0LC_0LC1LE_1LA0LD_1LB0RF_---1RD_1RG1RB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1856_03 : ~halts (TM_from_str "1RB0LC_0LC1LE_1LC1LD_1LE0LA_0LF0RG_0RA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RE_1RC1RD_1RE0RA_0RF0LG_0LA---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1856_04 : ~halts (TM_from_str "1RB0LC_0LC1LE_1LD1LC_1RB0LB_0RA1RF_1RG0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RE_1RD1RC_1LB0RB_0LA1LF_1LG0LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1856_05 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RB1LD_1RE1LB_0RF0RE_1RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1856_06 : ~halts (TM_from_str "1RB0LC_0LC1LF_0RD1LB_1LC1RE_1LC1RC_0LA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0LD1RB_1RC1LE_1RC1LC_0RA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1856_07 : ~halts (TM_from_str "1RB0LC_0LC1LF_1LD1LC_1RE0LB_1RG0RF_0RA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_1RD1RC_1LE0RB_1LG0LF_0LA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1856_08 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE0LA_1RA1RF_0RG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1856_09 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE0LG_1RA1RC_0RD---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1856_10 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE0RD_1RA1RC_0RF0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_1856_11 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE0RG_1LB1RC_0RF1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1856_12 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RD1LB_0RE1LE_1RA1RF_0RG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_1856_13 : ~halts (TM_from_str "1RB0LC_0LC1LF_1RG1LD_1RE1LB_1RC1RF_0RE0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1856_14 : ~halts (TM_from_str "1RB0LC_0LC1LG_0LF1RD_0RE0LB_1LC0RC_1RB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RG_0RF1LD_0LE0RB_1RC0LC_1LB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
