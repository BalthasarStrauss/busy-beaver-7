(* SBC7_5192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_00 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RF_1LE0RB_0LA1RF_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_01 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RF_1LE0RB_0LA1RF_0RD1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5192_02 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RG_1LE---_0LA1LF_0RC0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_03 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RG_1LE0RB_0LA1RF_---0LC_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_04 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RG_1LE0RB_0LA1RF_---0RD_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_05 : ~halts (TM_from_str "1RB0RC_0RC1LE_0LD1RG_1LE0RB_0LA1RF_---0RD_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5192_06 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD0LD_1LA0RG_1RD0LF_1LE0LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5192_07 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD1RA_1LD1LA_---0LF_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_0LD1LA_1RD1RA_---0RF_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5192_08 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD1RA_1LD1LA_---0LF_0LG0LD_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_0LD1LA_1RD1RA_---0RF_0RG0RD_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5192_09 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD0LB_1LB1RB_0LB1LF_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD0RB_1RB1LB_0RB1RF_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5192_10 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD1RA_1LB1LF_1LD1LE_0LB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD1LA_1RB1RF_1RD1RE_0RB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5192_11 : ~halts (TM_from_str "1RB0RC_0RC1LF_0LD0RD_0RE1LA_1LF1RG_0LG---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5192_12 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_13 : ~halts (TM_from_str "1RB0RC_0RC1LG_0LD1RD_0RE0RF_0LF0RB_1LG---_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5192_14 : ~halts (TM_from_str "1RB0RC_0RC1LG_0LD1RF_1LE---_0LA1RF_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
