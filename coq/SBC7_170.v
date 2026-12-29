(* SBC7_170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_170_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE1RD_1LB0RG_0RF0RE_1RD0LE_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_170_01 : ~halts (TM_from_str "1RB---_0LC0LB_1RF1LD_1LE1LG_0LC0RG_0RD0LE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LF1RD_1RE1RG_0RC0LG_0LD0RE_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_170_02 : ~halts (TM_from_str "1RB---_0LC0LC_0LA1LD_1RE1LF_1RF1RD_1RB0RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_170_03 : ~halts (TM_from_str "1RB---_0LC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_170_04 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RD1RE_1RB0RF_1RG0RD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_170_05 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RD1RE_1RB0RF_1RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_170_06 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RE1RA_1RF0RF_1RA1RG_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_170_07 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RE1RA_1RF0RF_1RA1RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_170_08 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RE1RA_1RF0RF_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_170_09 : ~halts (TM_from_str "1RB---_0LC0LC_0LF0RD_1RE1LB_1LC1RG_1LD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF0LD_1LE1RB_1RC1LG_1RD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_170_10 : ~halts (TM_from_str "1RB---_0LC0LC_0LF0RD_1RE1LB_1LF1RG_1LD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF0LD_1LE1RB_1RF1LG_1RD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_170_11 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE1LG_1LC1RD_1RA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE1RG_1RC1LD_1LA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_170_12 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE1LG_1LC1RD_1RA1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE1RG_1RC1LD_1LA1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_170_13 : ~halts (TM_from_str "1RB---_0LC0LC_0LG0RD_1RE0LB_0RF1RF_1LC1LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RG0LD_1LE0RB_0LF1LF_1RC1RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_170_14 : ~halts (TM_from_str "1RB---_0LC0LC_0LG0RD_1RE1LF_0RF0LC_1LG0LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RG0LD_1LE1RF_0LF0RC_1RG0RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
