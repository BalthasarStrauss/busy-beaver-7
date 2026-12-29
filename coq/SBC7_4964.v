(* SBC7_4964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_00 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RG_1LE0RB_1RC1LA_1RA0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_01 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RG_1LE0RB_1RC1LA_1RA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_4964_02 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RG_1LE0RF_1RC1LA_1RA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_03 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0LA_1LE1RF_0LF0LG_1RC1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_04 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD0RE_0RE---_1RA1LA_0LD1LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_05 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD0RF_0RE---_1RA1LA_0LD1LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4964_06 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD0RF_0RE1RA_1RC1LA_1LG1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_07 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1LG_1RB1LC_0LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1RG_1LB1RC_0RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_09 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1LG_1RB1LC_0LD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1RG_1LB1RC_0RD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_10 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RC_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LC_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_11 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LD0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RD0LA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_12 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LD0RE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RD0LE_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_13 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LA_0LE1RG_1RB1LC_0LD0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RA_0RE1LG_1LB1RC_0RD0LE_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4964_14 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1LE_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RF_1RD1RE_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
