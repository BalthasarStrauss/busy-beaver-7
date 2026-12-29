(* SBC7_4269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4269_00 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RD1RC_1LE0RE_0LF1RB_1RB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0LD1LC_1RE0LE_0RF1LB_1LB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4269_01 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RD1RC_1LE0RE_0LF1RB_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0LD1LC_1RE0LE_0RF1LB_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4269_02 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RF0LD_0RE---_1RC1LF_1LG0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0LF0RD_0LE---_1LC1RF_1RG0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4269_03 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LC1LD_1LE1LB_1RF0RF_0RC1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RC1RD_1RE1RB_1LF0LF_0LC1LF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4269_04 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LC1LD_1LE1LB_1RF0RF_0RC1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RC1RD_1RE1RB_1LF0LF_0LC1LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4269_05 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LD0RD_0LE1RB_1RF1LC_0RC---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RD0LD_0RE1LB_1LF1RC_0LC---_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4269_06 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE1RD_0RC1LB_0LF0LF_1RA1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE1LD_0LC1RB_0RF0RF_1LA1RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_4269_07 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LF0RD_0RE1RB_1RC0LB_1LE1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RF0LD_0LE1LB_1LC0RB_1RE1RC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4269_08 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LG0RD_0RE---_0RF1RE_1LC1LB_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_1RG0LD_0LE---_0LF1LE_1RC1RB_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_09 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_10 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_11 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_12 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_13 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4269_14 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1RA---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
