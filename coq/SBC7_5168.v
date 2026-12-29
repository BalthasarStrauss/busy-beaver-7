(* SBC7_5168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5168_00 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE1LD_0LE1LE_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE1RD_0RE1RE_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5168_01 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RE1LD_0LE1RE_0RF0LB_1LB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LE1RD_0RE1LE_0LF0RB_1RB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5168_02 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5168_03 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_5168_04 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF0LD_1RA1LE_1LB0RA_0RE---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF0RD_1LA1RE_1RB0LA_0LE---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_5168_05 : ~halts (TM_from_str "1RB0RC_0LC1LG_1RF0LD_1RA1LE_1LB0RA_0RE---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1LF0RD_1LA1RE_1RB0LA_0LE---_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5168_06 : ~halts (TM_from_str "1RB0RC_0LC1RB_0RD0RC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5168_07 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5168_08 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5168_09 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5168_10 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LD1LD_1RE0LB_1RA0RF_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5168_11 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LG1LD_0LE---_0RF0LB_1LB1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LC_1RG1RD_0RE---_0LF0RB_1RB1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5168_12 : ~halts (TM_from_str "1RB0RC_0LC1RD_0LD1LC_1RA1RE_0RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5168_13 : ~halts (TM_from_str "1RB0RC_0LC1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5168_14 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RC1RD_0RE0RA_1RF0LE_0LG---_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
