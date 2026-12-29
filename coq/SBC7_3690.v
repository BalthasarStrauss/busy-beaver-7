(* SBC7_3690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3690_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0LE_0LD0LF_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3690_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RB_0RF1LE_0LB0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3690_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RC_1LD1RD_---1LB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3690_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RC_1LD1RD_---1LB_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3690_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RE_0LD1RD_0RB---_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3690_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RF_1LA0LD_1RC0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3690_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RF_1LA0LE_1RC0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3690_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA0RF_1LA0LE_1RC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3690_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LA1LA_0LD1RD_0RB---_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3690_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LD1LA_0LC0RA_---1RC_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RD1RA_0RC0LA_---1LC_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3690_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LG_1LE1RD_0LC1LA_0LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RG_1RE1LD_0RC1RA_0RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3690_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LG_1LE1RD_0LC1LA_1LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RG_1RE1LD_0RC1RA_1RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3690_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_0LA---_1RF1LA_1LG1RB_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3690_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_0LA---_1RF1LF_1RG0LC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3690_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_1LE1RB_0LC1LA_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LD_1RE1LB_0RC1RA_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.
