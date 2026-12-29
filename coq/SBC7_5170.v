(* SBC7_5170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5170_00 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RF1LD_0LE0RB_1RC0LC_1LD1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5170_01 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LE0LD_1LB1RF_0RF0RD_0RA1RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_5170_02 : ~halts (TM_from_str "1RB0RC_0LC1RG_1LF1LD_0LE0LC_1LB0RA_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1RF1RD_0RE0RC_1RB0LA_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5170_03 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RC1RD_1RE0RA_1LE0LF_0LC1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5170_04 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LA_0RC---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RA_0LC---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5170_05 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LB_1RG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RB_1LG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5170_06 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB1LF_0RD0LA_1RE---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB1RF_0LD0RA_1LE---_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5170_07 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB1LF_0RD0LA_1RE0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB1RF_0LD0RA_1LE0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5170_08 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB1RF_0LD0LB_0RD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB1LF_0RD0RB_0LD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5170_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB1RF_0RD0LB_0RD0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB1LF_0LD0RB_0LD0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5170_10 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE0RC_0LC0LB_0RA---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE0LC_0RC0RB_0LA---_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5170_11 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE0RC_0LC0LB_0RA---_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE0LC_0RC0RB_0LA---_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5170_12 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5170_13 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5170_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF0LD_1LE1LB_0RD0LB_0RA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF0RD_1RE1RB_0LD0RB_0LA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
