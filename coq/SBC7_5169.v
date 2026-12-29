(* SBC7_5169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5169_00 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RC1RD_1RE0RA_1RF0LG_0LE---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5169_01 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RC1RD_1RE0RA_1RF0LG_1LE---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5169_02 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RF0LD_1LE1LF_0LC0LB_0RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LF0RD_1RE1RF_0RC0RB_0LA0LG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5169_03 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RF0LD_1LE1LF_0LC0LB_0RA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LF0RD_1RE1RF_0RC0RB_0LA0LG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5169_04 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RF0LD_1LE1LF_0LC0LB_0RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LF0RD_1RE1RF_0RC0RB_0LA0LG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5169_05 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RF0LD_1LE1LF_0LC0LB_0RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LF0RD_1RE1RF_0RC0RB_0LA1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5169_06 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RG0LD_1LE1LF_0RD0LB_0LC0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LG0RD_1RE1RF_0LD0RB_0RC0LF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5169_07 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LA0LD_1LB0RG_0RF0RD_0RA1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5169_08 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LA0LD_1LB0RG_0RF0RD_0RA1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5169_09 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RF1LD_0LE1RG_0LC0RG_0RA---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1LF1RD_0RE1LG_0RC0LG_0LA---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5169_10 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LB1LC_0RD0LA_---0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RB1RC_0LD0RA_---0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5169_11 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LB1LC_0RD0LA_0LC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RB1RC_0LD0RA_0RC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5169_12 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LB1RE_0RD0LA_---0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RB1LE_0LD0RA_---0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5169_13 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LB1RE_0RD0LA_0LC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RB1LE_0LD0RA_0RC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5169_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
