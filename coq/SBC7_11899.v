(* SBC7_11899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11899_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF1LB_0RA0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11899_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF1LB_0RA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11899_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF1RC_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11899_03 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF1RC_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11899_04 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF1RC_0RA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11899_05 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RD1LB_1LE0RF_1RE0LA_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11899_06 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA---_1LD1RG_0LG0LA_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA---_1RD1LG_0RG0RA_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11899_07 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA1LF_1LD0RD_1RG0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA1RF_1RD0LD_1LG0RG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11899_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RF0LD_1LA---_1LD1RG_1LC0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LF0RD_1RA---_1RD1LG_1RC0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11899_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RF0LD_1LA---_1LD1RG_1LD0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LF0RD_1RA---_1RD1LG_1RD0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11899_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RF0LD_1LA---_1RC1RG_1LD0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LF0RD_1RA---_1LC1LG_1RD0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11899_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RF1RD_1LE0LG_1RA0LD_1RB---_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11899_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB---_1LC1RB_1LG1LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA0LD_0LB---_1RC1LB_1RG1RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11899_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB---_1LC1RB_1LG1LF_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA0LD_0LB---_1RC1LB_1RG1RF_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011000 d1=011010 d1a=01101 *)
Lemma sbc7_11899_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA0RD_0RB1RG_1RD1LB_---0LD_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;0] 15000%N. Qed.
