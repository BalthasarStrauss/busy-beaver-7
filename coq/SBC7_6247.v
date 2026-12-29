(* SBC7_6247.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6247) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6247_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LA0RD_1RA0RE_0LC---_0RC1LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6247_01 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LA0RD_1RA1RE_0LB---_0RC1LG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6247_02 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1LB_0LE0LG_0RA0RA_1RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1RB_0RE0RG_0LA0LA_1LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_6247_03 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1LD_0LE0LD_0LF0LB_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1RD_0RE0RD_0RF0RB_1LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6247_04 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE0LD_0RB1LG_1RA0LF_0LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE0RD_0LB1RG_1LA0RF_0RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6247_05 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0LD_0LE1RG_1LC0LB_0RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6247_06 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RE0RD_---0RB_1LG0LA_1RC0LE_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1LE0LD_---0LB_1RG0RA_1LC0RE_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6247_07 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6247_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_---0RD_0LB1RE_1RF1RA_1RD0RD_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6247_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LB_1RE1LA_0RA0LF_0RD0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RB_1LE1RA_0LA0RF_0LD0RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6247_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LB_1RE1LA_0RA0LF_0RD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RB_1LE1RA_0LA0RF_0LD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6247_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LB_1RE1LA_0RA0RA_0RD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RB_1LE1RA_0LA0LA_0LD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6247_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LB_1RE1LA_1LF0RA_0RD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RB_1LE1RA_1RF0LA_0LD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6247_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0RD_0LC1RC_1RF1LD_0RA---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6247_14 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0RD_1RA0LC_1LD1LE_1RA0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE0LD_1LA0RC_1RD1RE_1LA0LB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
