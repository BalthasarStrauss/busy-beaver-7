(* SBC7_7690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7690_00 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD0LA_1RE0RD_0LB0LE_1RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7690_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD0LA_1RE1RD_0LB0LA_1RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7690_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD0LA_1RE1RD_0LB0LA_1RG---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_7690_03 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD0RG_1LE0LA_1RE0RA_0RB1RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7690_04 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD1LG_0RE0LF_1LF1RB_0LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_0RD1RG_0LE0RF_1RF1LB_0RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010010 d1=110110 d1a=1101 *)
Lemma sbc7_7690_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_0LD1RG_1LE0LA_1RE0RA_0RB1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_7690_06 : ~halts (TM_from_str "1RB1LC_0RC1RF_0RD0LD_0LE0LA_1LA1RF_1RG---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_0LD0RD_0RE0RA_1RA1LF_1LG---_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_7690_07 : ~halts (TM_from_str "1RB1LC_0RC1RF_0RD0RG_1LE1LD_1LF0LF_0LA1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_0LD0LG_1RE1RD_1RF0RF_0RA1RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_7690_08 : ~halts (TM_from_str "1RB1LC_0RC1RF_0RD1RF_1LE1LD_1LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_0LD1LF_1RE1RD_1RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7690_09 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7690_10 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF0LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF0RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7690_11 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF0LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF0RG_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7690_12 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF0LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF0RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7690_13 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF0RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF0LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7690_14 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LD_0RA---_0LF1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RD_0LA---_0RF1RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
